module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07115.Defs

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Generating Function and Evaluation of the Partition Asymptotic Series

This module establishes O'Sullivan's generating function identity for the partition asymptotic
coefficients $c_m$ on both the complex unit disc $|z| < 1$ and the real interval $(-1, 1)$,
proves convergence of $\sum_{m=0}^\infty c_m / n^{m/2}$ for every positive integer $n \ge 1$,
and evaluates the infinite series in closed form.

## Main declarations

* `Papers.arxiv_2402_07115.hasSum_generatingFunction_complex`: O'Sullivan's generating function
  identity on the complex unit disc `‖z‖ < 1`.
* `Papers.arxiv_2402_07115.hasSum_generatingFunction_real`: real-variable generating function
  identity on `|z| < 1` (`\eqref{eq10}`).
* `Papers.arxiv_2402_07115.summable_coeffC_div_rpow`:
  convergence of the infinite asymptotic series $\sum_{m=0}^\infty c_m / n^{m/2}$ for $n \ge 1$.
* `Papers.arxiv_2402_07115.hasSum_coeffC_div_rpow_eq`,
  `Papers.arxiv_2402_07115.tsum_coeffC_div_rpow_eq`:
  evaluation of $\sum_{m=0}^\infty c_m / n^{m/2}$ in terms of
  $\mu(n) = \frac{\pi}{6}\sqrt{24n - 1}$.

## Source correspondence

* `main.tex` (arXiv:2402.07115):
  - `\eqref{eq10}` (line 404): `Papers.arxiv_2402_07115.hasSum_generatingFunction_real`,
    `Papers.arxiv_2402_07115.hasSum_generatingFunction_complex`.
  - Line 62 (convergence for $n \ge 1$) and line 204 (evaluation identity):
    `Papers.arxiv_2402_07115.summable_coeffC_div_rpow`,
    `Papers.arxiv_2402_07115.hasSum_coeffC_div_rpow_eq`,
    `Papers.arxiv_2402_07115.tsum_coeffC_div_rpow_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_07115

/-! ### Complex-analytic generating function and derivatives on the unit disc -/

private noncomputable def genA : ℂ := (Real.pi : ℂ) / 6

private noncomputable def genS (z : ℂ) : ℂ := (1 - z ^ 2) ^ (1 / 2 : ℂ)

private noncomputable def genW (z : ℂ) : ℂ := z / (1 + genS z)

private noncomputable def genU (z : ℂ) : ℂ := Complex.exp (-genA * genW z)

private noncomputable def genV (z : ℂ) : ℂ := (1 - genW z ^ 2)⁻¹

private noncomputable def genF (z : ℂ) : ℂ := -(2 / genA) * genU z * genV z

private noncomputable def genFAlt (z : ℂ) : ℂ :=
  -(1 / genA) * genU z * (1 + (1 - z ^ 2) ^ (-(1 / 2 : ℂ)))

private noncomputable def genFun (z : ℂ) : ℂ :=
  Complex.exp (-genA * genW z) *
    ((1 - z ^ 2)⁻¹ - (1 / genA) * z * (1 - z ^ 2) ^ (-(3 / 2 : ℂ)))

private theorem genA_ne_zero : genA ≠ 0 := by
  simp [genA, Real.pi_ne_zero]

private theorem one_sub_sq_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - z ^ 2).re := by
  have hz_norm : ‖z‖ < 1 := by simpa using hz
  have hz_sq : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz_norm (by norm_num)
  have hre : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private theorem one_sub_sq_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inl (one_sub_sq_re_pos hz))

private theorem one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)

private theorem genS_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (genS z).re := by
  rw [genS, show (1 / 2 : ℂ) = (2⁻¹ : ℂ) by norm_num, Complex.cpow_inv_two_re]
  have hre : 0 < (1 - z ^ 2).re := one_sub_sq_re_pos hz
  have hnorm : 0 ≤ ‖1 - z ^ 2‖ := norm_nonneg _
  exact Real.sqrt_pos.mpr (by positivity)

private theorem genS_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : genS z ≠ 0 := by
  intro h
  have hpos := genS_re_pos hz
  simp [h] at hpos

private theorem one_add_genS_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + genS z ≠ 0 := by
  intro h
  have hpos := genS_re_pos hz
  have hre : (1 + genS z).re = 0 := by simp [h]
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

private theorem genS_sq (z : ℂ) : genS z ^ 2 = 1 - z ^ 2 := by
  rw [genS, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    Complex.cpow_nat_inv_pow _ (by norm_num)]

private theorem genW_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    genW z = (z / 2) * (1 + genW z ^ 2) := by
  have h1 : 1 + genS z ≠ 0 := one_add_genS_ne_zero hz
  have hz2 : z ^ 2 = 1 - genS z ^ 2 := by rw [genS_sq z]; ring
  rw [genW]
  field_simp [h1]
  rw [hz2]
  ring

private theorem one_sub_genW_sq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - genW z ^ 2 = 2 * genS z / (1 + genS z) := by
  have h1 : 1 + genS z ≠ 0 := one_add_genS_ne_zero hz
  have hz2 : z ^ 2 = 1 - genS z ^ 2 := by rw [genS_sq z]; ring
  rw [genW]
  field_simp [h1]
  rw [hz2]
  ring

private theorem one_sub_genW_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - genW z ^ 2 ≠ 0 := by
  rw [one_sub_genW_sq hz]
  exact div_ne_zero (mul_ne_zero two_ne_zero (genS_ne_zero hz)) (one_add_genS_ne_zero hz)

private theorem genV_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    genV z = (1 + genS z) / (2 * genS z) := by
  rw [genV, one_sub_genW_sq hz, inv_div]

private theorem genF_eq_genFAlt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    genF z = genFAlt z := by
  have hs : genS z ≠ 0 := genS_ne_zero hz
  have hinv : (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) = (genS z)⁻¹ := Complex.cpow_neg _ _
  rw [genF, genFAlt, genV_eq hz, hinv]
  field_simp [genA_ne_zero, hs]
  ring

private theorem hasDerivAt_one_sub_sq (z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ 1 - x ^ 2) (-2 * z) z := by
  have h := ((hasDerivAt_id z).pow 2).const_sub (1 : ℂ)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, mul_one, id_eq]
  ring

private theorem hasDerivAt_genS {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt genS (-z / genS z) z := by
  have h := (hasDerivAt_one_sub_sq z).cpow_const (c := (1 / 2 : ℂ)) (one_sub_sq_mem_slitPlane hz)
  refine h.congr_deriv ?_
  have hexp : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
  have hinv : (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) = (genS z)⁻¹ := Complex.cpow_neg _ _
  rw [hexp, hinv]
  ring

private theorem hasDerivAt_genW {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt genW ((genS z * (1 + genS z))⁻¹) z := by
  have h1 : 1 + genS z ≠ 0 := one_add_genS_ne_zero hz
  have hs : genS z ≠ 0 := genS_ne_zero hz
  have hz2 : z ^ 2 = 1 - genS z ^ 2 := by rw [genS_sq z]; ring
  have h := (hasDerivAt_id z).fun_div ((hasDerivAt_genS hz).const_add 1) h1
  refine h.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hs, h1]
  rw [hz2]
  ring

private theorem hasDerivAt_genU {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt genU (-genA * (genS z * (1 + genS z))⁻¹ * genU z) z := by
  have h := ((hasDerivAt_genW hz).const_mul (-genA)).cexp
  refine h.congr_deriv ?_
  dsimp only [genU]
  ring

private theorem hasDerivAt_one_add_inv_genS {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun x : ℂ ↦ 1 + (1 - x ^ 2) ^ (-(1 / 2 : ℂ)))
      (z * (1 - z ^ 2) ^ (-(3 / 2 : ℂ))) z := by
  have h := ((hasDerivAt_one_sub_sq z).cpow_const (c := -(1 / 2 : ℂ))
    (one_sub_sq_mem_slitPlane hz)).const_add (1 : ℂ)
  refine h.congr_deriv ?_
  have hexp : -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) := by norm_num
  rw [hexp]
  ring

private theorem hasDerivAt_genFAlt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt genFAlt (genFun z) z := by
  have h := ((hasDerivAt_genU hz).const_mul (-(1 / genA))).fun_mul (hasDerivAt_one_add_inv_genS hz)
  refine h.congr_deriv ?_
  have hs : genS z ≠ 0 := genS_ne_zero hz
  have h1 : 1 + genS z ≠ 0 := one_add_genS_ne_zero hz
  have hinv : (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) = (genS z)⁻¹ := Complex.cpow_neg _ _
  have hsq : 1 - z ^ 2 = genS z ^ 2 := (genS_sq z).symm
  have hterm1 :
      (-(1 / genA) * (-genA * (genS z * (1 + genS z))⁻¹ * genU z)) *
          (1 + (1 - z ^ 2) ^ (-(1 / 2 : ℂ))) =
        genU z * (1 - z ^ 2)⁻¹ := by
    rw [hinv, hsq]
    field_simp [genA_ne_zero, hs, h1]
    ring
  rw [hterm1]
  dsimp only [genFun, genU]
  ring

private theorem hasDerivAt_genF {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt genF (genFun z) z := by
  refine (hasDerivAt_genFAlt hz).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
  exact genF_eq_genFAlt hx

private theorem differentiableOn_genW : DifferentiableOn ℂ genW (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_genW hz).differentiableAt.differentiableWithinAt

private theorem differentiableOn_genU : DifferentiableOn ℂ genU (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_genU hz).differentiableAt.differentiableWithinAt

private theorem differentiableOn_genV : DifferentiableOn ℂ genV (Metric.ball 0 1) := by
  intro z hz
  have hw : DifferentiableAt ℂ genW z := (hasDerivAt_genW hz).differentiableAt
  exact (((differentiableAt_const (1 : ℂ)).fun_sub (hw.pow 2)).inv
    (one_sub_genW_sq_ne_zero hz)).differentiableWithinAt

private theorem differentiableOn_genFun : DifferentiableOn ℂ genFun (Metric.ball 0 1) := by
  intro z hz
  have hu : DifferentiableAt ℂ genU z := (hasDerivAt_genU hz).differentiableAt
  have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ (1 - x ^ 2)⁻¹) z :=
    (hasDerivAt_one_sub_sq z).differentiableAt.inv (one_sub_sq_ne_zero hz)
  have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ (1 - x ^ 2) ^ (-(3 / 2 : ℂ))) z :=
    (hasDerivAt_one_sub_sq z).differentiableAt.cpow_const (one_sub_sq_mem_slitPlane hz)
  have hsub : DifferentiableAt ℂ
      (fun x : ℂ ↦ (1 - x ^ 2)⁻¹ - (1 / genA) * x * (1 - x ^ 2) ^ (-(3 / 2 : ℂ))) z :=
    h1.fun_sub (((differentiableAt_const (1 / genA)).fun_mul differentiableAt_id).fun_mul h2)
  exact (hu.fun_mul hsub).differentiableWithinAt

/-! ### Formal Taylor power series and Lagrange–Bürmann coefficient computation -/

private noncomputable def taylorPS (h : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n h 0 / (Nat.factorial n : ℂ)

private theorem coeff_taylorPS (h : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS h) = iteratedDeriv n h 0 / (Nat.factorial n : ℂ) :=
  PowerSeries.coeff_mk n _

private theorem constantCoeff_taylorPS (h : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorPS h) = h 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorPS]
  simp

private theorem contDiffAt_zero_of_differentiableOn {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n h 0 := by
  have hana : AnalyticAt ℂ h 0 :=
    (hh.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self zero_lt_one)
  exact hana.contDiffAt.of_le le_top

private theorem taylorPS_congr_ball {g h : ℂ → ℂ} (hgh : Set.EqOn g h (Metric.ball 0 1)) :
    taylorPS g = taylorPS h := by
  ext n
  rw [coeff_taylorPS, coeff_taylorPS,
    hgh.iteratedDeriv_of_isOpen Metric.isOpen_ball n (Metric.mem_ball_self zero_lt_one)]

private theorem taylorPS_const (c : ℂ) :
    taylorPS (fun _ ↦ c) = PowerSeries.C c := by
  ext n
  rw [coeff_taylorPS, PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_succ']

private theorem taylorPS_id : taylorPS id = PowerSeries.X := by
  ext n
  rw [coeff_taylorPS, iteratedDeriv_id, PowerSeries.coeff_X]
  rcases n with _ | _ | n <;> simp

private theorem taylorPS_add {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    taylorPS (fun z ↦ g z + h z) = taylorPS g + taylorPS h := by
  ext n
  rw [coeff_taylorPS, map_add, coeff_taylorPS, coeff_taylorPS,
    iteratedDeriv_fun_add (contDiffAt_zero_of_differentiableOn hg n)
      (contDiffAt_zero_of_differentiableOn hh n), add_div]

private theorem taylorPS_const_mul (c : ℂ) (h : ℂ → ℂ) :
    taylorPS (fun z ↦ c * h z) = PowerSeries.C c * taylorPS h := by
  ext n
  rw [coeff_taylorPS, PowerSeries.coeff_C_mul, coeff_taylorPS,
    iteratedDeriv_const_mul_field, mul_div_assoc]

private theorem taylorPS_mul {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    taylorPS (fun z ↦ g z * h z) = taylorPS g * taylorPS h := by
  ext n
  rw [coeff_taylorPS, iteratedDeriv_fun_mul (contDiffAt_zero_of_differentiableOn hg n)
      (contDiffAt_zero_of_differentiableOn hh n), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac :
      (n.choose i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (n - i) : ℂ) =
        (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
  have h1 : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h2 : (Nat.factorial (n - i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have h3 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_taylorPS, coeff_taylorPS]
  field_simp [h1, h2, h3]
  rw [← hfac]
  ring

private theorem taylorPS_pow {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    taylorPS (fun z ↦ g z ^ k) = taylorPS g ^ k := by
  induction k with
  | zero => simp [taylorPS_const]
  | succ k ih =>
    have hpow : (fun z ↦ g z ^ (k + 1)) = (fun z ↦ (fun w ↦ g w ^ k) z * g z) := by
      ext z; simp [pow_succ]
    have hgk : DifferentiableOn ℂ (fun z ↦ g z ^ k) (Metric.ball 0 1) := hg.pow k
    rw [hpow, taylorPS_mul hgk hg, ih, pow_succ]

private theorem taylorPS_deriv (h : ℂ → ℂ) :
    taylorPS (deriv h) = PowerSeries.derivative (taylorPS h) := by
  ext n
  rw [coeff_taylorPS, PowerSeries.coeff_derivative, coeff_taylorPS, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h1 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h1, h2]

private noncomputable def genPhi : PowerSeries ℂ :=
  PowerSeries.C (1 / 2 : ℂ) * (1 + PowerSeries.X ^ 2)

private theorem genPhi_isUnit : IsUnit (PowerSeries.constantCoeff genPhi) := by
  rw [genPhi, map_mul, PowerSeries.constantCoeff_C, map_add, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow two_ne_zero, add_zero, mul_one]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private noncomputable def genT : PowerSeries ℂ :=
  PowerSeries.lagrangeSeries genPhi genPhi_isUnit

private theorem hasSubst_genT : PowerSeries.HasSubst genT :=
  PowerSeries.hasSubst_lagrangeSeries genPhi genPhi_isUnit

private theorem subst_C_eq (c : ℂ) {S : PowerSeries ℂ} :
    (PowerSeries.C c).subst S = PowerSeries.C c := by
  rw [PowerSeries.subst_C]
  rfl

private theorem taylorPS_genW : taylorPS genW = genT := by
  have hw0 : PowerSeries.constantCoeff (taylorPS genW) = 0 := by
    simp [constantCoeff_taylorPS, genW]
  have hTs : PowerSeries.HasSubst (taylorPS genW) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  have hw_eq : Set.EqOn genW (fun z ↦ ((1 / 2 : ℂ) * z) * (1 + genW z ^ 2)) (Metric.ball 0 1) := by
    intro z hz
    rw [genW_eq hz]
    ring
  have hdiff1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (Metric.ball 0 1) :=
    (differentiable_const _ |>.mul differentiable_id).differentiableOn
  have hW2 : DifferentiableOn ℂ (fun z : ℂ ↦ genW z ^ 2) (Metric.ball 0 1) :=
    differentiableOn_genW.pow 2
  have hdiff2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + genW z ^ 2) (Metric.ball 0 1) :=
    (differentiableOn_const 1).add hW2
  have hT_mul :
      taylorPS genW =
        (PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X) * (1 + taylorPS genW ^ 2) := by
    conv_lhs =>
      rw [taylorPS_congr_ball hw_eq, taylorPS_mul hdiff1 hdiff2,
        show (fun z : ℂ ↦ (1 / 2 : ℂ) * z) = (fun z ↦ (1 / 2 : ℂ) * id z) from rfl,
        taylorPS_const_mul (1 / 2 : ℂ) id, taylorPS_id,
        taylorPS_add (differentiableOn_const 1) hW2,
        taylorPS_const, map_one, taylorPS_pow differentiableOn_genW 2]
  have hsubst_one : (1 : PowerSeries ℂ).subst (taylorPS genW) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hTs, map_one]
  have hsubst :
      genPhi.subst (taylorPS genW) =
        PowerSeries.C (1 / 2 : ℂ) * (1 + taylorPS genW ^ 2) := by
    rw [genPhi, PowerSeries.subst_mul hTs, subst_C_eq, PowerSeries.subst_add hTs,
      hsubst_one, PowerSeries.subst_pow hTs, PowerSeries.subst_X hTs]
  have hfix : taylorPS genW = PowerSeries.X * genPhi.subst (taylorPS genW) := by
    rw [hsubst]
    linear_combination hT_mul
  exact (PowerSeries.eq_lagrangeSeries_iff genPhi genPhi_isUnit).mpr ⟨hw0, hfix⟩

private theorem eq_of_derivative_eq_mul_right {M S₁ S₂ : PowerSeries ℂ}
    (h1 : PowerSeries.derivative S₁ = S₁ * M)
    (h2 : PowerSeries.derivative S₂ = S₂ * M)
    (hc : PowerSeries.constantCoeff S₁ = PowerSeries.constantCoeff S₂) : S₁ = S₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    | succ k =>
      have hk1 := congrArg (PowerSeries.coeff k) h1
      have hk2 := congrArg (PowerSeries.coeff k) h2
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hk1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hk2
      have hsum :
          ∑ p ∈ Finset.antidiagonal k,
              PowerSeries.coeff p.1 S₁ * PowerSeries.coeff p.2 M =
            ∑ p ∈ Finset.antidiagonal k,
              PowerSeries.coeff p.1 S₂ * PowerSeries.coeff p.2 M := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_add := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 < k + 1 := by omega
        rw [ih p.1 hp1]
      have hmul :
          PowerSeries.coeff (k + 1) S₁ * ((k : ℂ) + 1) =
            PowerSeries.coeff (k + 1) S₂ * ((k : ℂ) + 1) :=
        hk1.trans (hsum.trans hk2.symm)
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k) hmul

private theorem taylorPS_genU :
    taylorPS genU = (PowerSeries.exp ℂ).subst (PowerSeries.C (-genA) * genT) := by
  have harg0 : PowerSeries.constantCoeff (PowerSeries.C (-genA) * genT) = 0 := by
    simp [PowerSeries.constantCoeff_lagrangeSeries, genT]
  have hargs : PowerSeries.HasSubst (PowerSeries.C (-genA) * genT) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' harg0
  let S : PowerSeries ℂ := (PowerSeries.exp ℂ).subst (PowerSeries.C (-genA) * genT)
  have hcS : PowerSeries.constantCoeff S = 1 := by
    dsimp only [S]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero harg0]
    simp
  have hdS :
      PowerSeries.derivative S = S * (PowerSeries.C (-genA) * PowerSeries.derivative genT) := by
    dsimp only [S]
    rw [PowerSeries.derivative_subst hargs, PowerSeries.derivative_exp,
      Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  have hu_deriv : Set.EqOn (deriv genU) (fun z ↦ -genA * (deriv genW z * genU z))
      (Metric.ball 0 1) := by
    intro z hz
    dsimp only
    rw [(hasDerivAt_genU hz).deriv, (hasDerivAt_genW hz).deriv]
    ring
  have hdW_diff : DifferentiableOn ℂ (deriv genW) (Metric.ball 0 1) :=
    differentiableOn_genW.deriv Metric.isOpen_ball
  have hdU :
      PowerSeries.derivative (taylorPS genU) =
        taylorPS genU * (PowerSeries.C (-genA) * PowerSeries.derivative genT) := by
    rw [← taylorPS_deriv genU, taylorPS_congr_ball hu_deriv, taylorPS_const_mul (-genA),
      taylorPS_mul hdW_diff differentiableOn_genU, taylorPS_deriv genW, taylorPS_genW]
    ring
  have hcU : PowerSeries.constantCoeff (taylorPS genU) = 1 := by
    simp [constantCoeff_taylorPS, genU, genW]
  exact eq_of_derivative_eq_mul_right hdU hdS (hcU.trans hcS.symm)

private noncomputable def genQ : PowerSeries ℂ := 1 - PowerSeries.X ^ 2

private theorem constantCoeff_genQ : PowerSeries.constantCoeff genQ = 1 := by
  simp [genQ]

private theorem taylorPS_genV :
    taylorPS genV = (genQ⁻¹).subst genT := by
  have hq_inv : genQ⁻¹ * genQ = 1 := by
    refine PowerSeries.inv_mul_cancel genQ ?_
    simp [constantCoeff_genQ]
  have h1_sub_T : PowerSeries.constantCoeff (1 - genT ^ 2) ≠ 0 := by
    simp [genT, PowerSeries.constantCoeff_lagrangeSeries]
  have hLHS_mul : taylorPS genV * (1 - genT ^ 2) = 1 := by
    have hv_eq : Set.EqOn (fun z ↦ genV z * (1 - genW z ^ 2)) (fun _ ↦ (1 : ℂ))
        (Metric.ball 0 1) := by
      intro z hz
      exact inv_mul_cancel₀ (one_sub_genW_sq_ne_zero hz)
    have hdiff_sub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - genW z ^ 2) (Metric.ball 0 1) :=
      (differentiableOn_const 1).sub (differentiableOn_genW.pow 2)
    have hsub_ps : taylorPS (fun z : ℂ ↦ 1 - genW z ^ 2) = 1 - genT ^ 2 := by
      have hneg :
          (fun z : ℂ ↦ 1 - genW z ^ 2) = (fun z ↦ (1 : ℂ) + (fun w ↦ (-1 : ℂ) * genW w ^ 2) z) := by
        ext z; ring
      have hdiff_neg : DifferentiableOn ℂ (fun w : ℂ ↦ (-1 : ℂ) * genW w ^ 2) (Metric.ball 0 1) :=
        (differentiableOn_const (-1 : ℂ)).mul (differentiableOn_genW.pow 2)
      rw [hneg, taylorPS_add (differentiableOn_const 1) hdiff_neg,
        taylorPS_const, map_one, taylorPS_const_mul (-1 : ℂ),
        taylorPS_pow differentiableOn_genW 2, taylorPS_genW, map_neg, map_one, neg_one_mul,
        sub_eq_add_neg]
    rw [← hsub_ps, ← taylorPS_mul differentiableOn_genV hdiff_sub, taylorPS_congr_ball hv_eq,
      taylorPS_const, map_one]
  have hsubst_one : (1 : PowerSeries ℂ).subst genT = 1 := by
    rw [← PowerSeries.coe_substAlgHom hasSubst_genT, map_one]
  have hRHS_mul : (genQ⁻¹).subst genT * (1 - genT ^ 2) = 1 := by
    have hq_subst : genQ.subst genT = 1 - genT ^ 2 := by
      rw [genQ, PowerSeries.subst_sub hasSubst_genT, hsubst_one,
        PowerSeries.subst_pow hasSubst_genT, PowerSeries.subst_X hasSubst_genT]
    rw [← hq_subst, ← PowerSeries.subst_mul hasSubst_genT, hq_inv, hsubst_one]
  rw [(PowerSeries.eq_inv_iff_mul_eq_one h1_sub_T).mpr hLHS_mul,
    (PowerSeries.eq_inv_iff_mul_eq_one h1_sub_T).mpr hRHS_mul]

private noncomputable def genE0 : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (PowerSeries.C (-genA) * PowerSeries.X)

private noncomputable def genG : PowerSeries ℂ :=
  PowerSeries.C (-(2 / genA)) * genE0 * genQ⁻¹

private theorem taylorPS_genF : taylorPS genF = genG.subst genT := by
  have hcx : PowerSeries.HasSubst (PowerSeries.C (-genA) * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hE0_subst : genE0.subst genT = taylorPS genU := by
    rw [genE0, taylorPS_genU, PowerSeries.subst_comp_subst_apply hcx hasSubst_genT,
      PowerSeries.subst_mul hasSubst_genT, subst_C_eq, PowerSeries.subst_X hasSubst_genT]
  have hF_eq : genF = fun z ↦ -(2 / genA) * (genU z * genV z) := by
    ext z; rw [genF]; ring
  rw [hF_eq, taylorPS_const_mul (-(2 / genA)),
    taylorPS_mul differentiableOn_genU differentiableOn_genV,
    ← hE0_subst, taylorPS_genV, genG, PowerSeries.subst_mul hasSubst_genT,
    PowerSeries.subst_mul hasSubst_genT, subst_C_eq, mul_assoc]

private theorem taylorPS_genFun :
    taylorPS genFun = PowerSeries.derivative (genG.subst genT) := by
  have hderiv : Set.EqOn (deriv genF) genFun (Metric.ball 0 1) :=
    fun z hz ↦ (hasDerivAt_genF hz).deriv
  rw [← taylorPS_congr_ball hderiv, taylorPS_deriv genF, taylorPS_genF]

private theorem coeff_X_mul_eq_coeff_succ_X_sq_mul (H : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * H) =
      PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * H) := by
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul']
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
    simp

private theorem coeff_derivative_genG_mul_genPhi_pow (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.derivative genG * genPhi ^ (m + 1)) =
      -((m + 1 : ℂ) / (genA * (2 : ℂ) ^ m)) *
        PowerSeries.coeff (m + 1) (genE0 * (1 + PowerSeries.X ^ 2) ^ m) := by
  have hC2 : PowerSeries.C (1 / 2 : ℂ) * (2 : PowerSeries ℂ) = 1 := by
    ext n
    cases n <;> simp [PowerSeries.coeff_C]
  have hdPhi : PowerSeries.derivative genPhi = PowerSeries.X := by
    rw [genPhi, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      Derivation.map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, pow_one, Nat.cast_ofNat]
    calc
      PowerSeries.C (1 / 2 : ℂ) * (2 * PowerSeries.X)
        = (PowerSeries.C (1 / 2 : ℂ) * 2) * PowerSeries.X := by ring
      _ = PowerSeries.X := by rw [hC2, one_mul]
  have hleib :
      PowerSeries.derivative (genG * genPhi ^ (m + 1)) =
        PowerSeries.derivative genG * genPhi ^ (m + 1) +
          (m + 1) • (PowerSeries.X * (genG * genPhi ^ m)) := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow, hdPhi, Nat.add_sub_cancel, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff m) hleib
  rw [PowerSeries.coeff_derivative, map_add, map_nsmul, coeff_X_mul_eq_coeff_succ_X_sq_mul,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hcoeff
  have hdiff :
      PowerSeries.coeff m (PowerSeries.derivative genG * genPhi ^ (m + 1)) =
        ((m : ℂ) + 1) *
          PowerSeries.coeff (m + 1) (genG * genPhi ^ m * (genPhi - PowerSeries.X ^ 2)) := by
    have hmul_sub :
        genG * genPhi ^ (m + 1) - PowerSeries.X ^ 2 * (genG * genPhi ^ m) =
          genG * genPhi ^ m * (genPhi - PowerSeries.X ^ 2) := by
      rw [pow_succ]
      ring
    rw [← hmul_sub, map_sub]
    linear_combination -hcoeff
  have hphi_sub : genPhi - PowerSeries.X ^ 2 = PowerSeries.C (1 / 2 : ℂ) * genQ := by
    rw [genPhi, genQ]
    linear_combination (PowerSeries.X ^ 2) * hC2
  have hphi_pow :
      genPhi ^ m = PowerSeries.C ((1 / 2 : ℂ) ^ m) * (1 + PowerSeries.X ^ 2) ^ m := by
    rw [genPhi, mul_pow, ← map_pow]
  have hq_inv : genQ⁻¹ * genQ = 1 := by
    refine PowerSeries.inv_mul_cancel genQ ?_
    simp [constantCoeff_genQ]
  have hprod :
      genG * genPhi ^ m * (genPhi - PowerSeries.X ^ 2) =
        PowerSeries.C (-(1 / (genA * (2 : ℂ) ^ m))) * (genE0 * (1 + PowerSeries.X ^ 2) ^ m) := by
    rw [hphi_sub, hphi_pow, genG]
    calc
      PowerSeries.C (-(2 / genA)) * genE0 * genQ⁻¹ *
          (PowerSeries.C ((1 / 2 : ℂ) ^ m) * (1 + PowerSeries.X ^ 2) ^ m) *
          (PowerSeries.C (1 / 2 : ℂ) * genQ)
        = (PowerSeries.C (-(2 / genA)) * PowerSeries.C (1 / 2 : ℂ) *
              PowerSeries.C ((1 / 2 : ℂ) ^ m)) *
            (genQ⁻¹ * genQ) * (genE0 * (1 + PowerSeries.X ^ 2) ^ m) := by ring
      _ = PowerSeries.C (-(1 / (genA * (2 : ℂ) ^ m))) *
            (genE0 * (1 + PowerSeries.X ^ 2) ^ m) := by
        rw [hq_inv, mul_one, ← map_mul, ← map_mul]
        congr 2
        field_simp [genA_ne_zero]
        rw [← mul_pow]
        norm_num
  rw [hdiff, hprod, PowerSeries.coeff_C_mul]
  ring

private theorem coeff_genE0 (j : ℕ) :
    PowerSeries.coeff j genE0 = (-genA) ^ j / (Nat.factorial j : ℂ) := by
  have hcx : PowerSeries.HasSubst (PowerSeries.C (-genA) * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [genE0, PowerSeries.coeff_subst' hcx]
  have hsingle :
      (finsum fun d : ℕ ↦
          PowerSeries.coeff d (PowerSeries.exp ℂ) •
            PowerSeries.coeff j ((PowerSeries.C (-genA) * PowerSeries.X) ^ d)) =
        PowerSeries.coeff j (PowerSeries.exp ℂ) •
          PowerSeries.coeff j ((PowerSeries.C (-genA) * PowerSeries.X) ^ j) := by
    refine finsum_eq_single _ j fun d hd ↦ ?_
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hd.symm, smul_zero]
  rw [hsingle, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
    PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast]
  simp [div_eq_mul_inv, mul_comm]

private theorem coeff_genFun_taylorPS (m : ℕ) :
    PowerSeries.coeff m (taylorPS genFun) = (Real.sqrt 24 : ℂ) ^ m * (coeffC m : ℂ) := by
  have h1 :
      PowerSeries.coeff m (taylorPS genFun) =
        PowerSeries.coeff m (PowerSeries.derivative genG * genPhi ^ (m + 1)) := by
    rw [taylorPS_genFun, PowerSeries.coeff_derivative, mul_comm _ ((m : ℂ) + 1),
      ← Nat.cast_add_one, ← nsmul_eq_mul, genT, PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries]
  rw [h1, coeff_derivative_genG_mul_genPhi_pow]
  have hpow :
      (1 + PowerSeries.X ^ 2 : PowerSeries ℂ) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.C (m.choose k : ℂ) * PowerSeries.X ^ (2 * k) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm, show ((m.choose k : ℕ) : PowerSeries ℂ) =
      PowerSeries.C (m.choose k : ℂ) by simp]
  rw [hpow, Finset.mul_sum, map_sum]
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (m + 1)
            (genE0 * (PowerSeries.C (m.choose k : ℂ) * PowerSeries.X ^ (2 * k)))) =
        ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          (m.choose k : ℂ) * ((-genA) ^ (m + 1 - 2 * k) / (Nat.factorial (m + 1 - 2 * k) : ℂ)) := by
    have hsub : Finset.range ((m + 1) / 2 + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : 2 * k ≤ m + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [← mul_assoc, mul_comm genE0, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow', ite_eq_left hk_le, coeff_genE0]
    · intro k _ hkn
      have hk_gt : ¬ 2 * k ≤ m + 1 := by
        intro hle
        exact hkn (Finset.mem_range.mpr (by omega))
      rw [← mul_assoc, mul_comm genE0, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul_X_pow', ite_eq_right hk_gt, mul_zero]
  rw [hsum_eq, Finset.mul_sum]
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hcoeffC_cast :
      (Real.sqrt 24 : ℂ) ^ m * (coeffC m : ℂ) =
        ((-1 : ℂ) ^ m / (2 : ℂ) ^ m) *
          ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
            (((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) /
              ((Nat.factorial (m + 1 - 2 * k) : ℕ) : ℂ)) *
            genA ^ ((m : ℤ) - 2 * (k : ℤ)) := by
    rw [coeffC_def, h24]
    push_cast
    have hsqrt6 : (Real.sqrt 6 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    have hpre :
        (2 * (Real.sqrt 6 : ℂ)) ^ m * ((-1 : ℂ) ^ m / (4 * (Real.sqrt 6 : ℂ)) ^ m) =
          (-1 : ℂ) ^ m / (2 : ℂ) ^ m := by
      rw [mul_pow, mul_pow, show (4 : ℂ) ^ m = (2 : ℂ) ^ m * (2 : ℂ) ^ m by rw [← mul_pow]; ring]
      field_simp [hsqrt6]
    rw [← mul_assoc, hpre]
    rfl
  rw [hcoeffC_cast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ m + 1 := by
    have := Finset.mem_range.mp hk
    omega
  have hch :
      ((m : ℂ) + 1) * (m.choose k : ℂ) =
        ((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) := by
    exact_mod_cast (mul_comm (m + 1) (m.choose k) ▸ Nat.choose_mul_succ_eq m k)
  have hsign : (-1 : ℂ) ^ (m + 1 - 2 * k) = -((-1 : ℂ) ^ m) := by
    have hpow_even : (-1 : ℂ) ^ (2 * k) = 1 := by simp [pow_mul]
    have hadd : m + 1 - 2 * k + 2 * k = m + 1 := by omega
    calc
      (-1 : ℂ) ^ (m + 1 - 2 * k) = (-1 : ℂ) ^ (m + 1 - 2 * k) * (-1 : ℂ) ^ (2 * k) := by
        rw [hpow_even, mul_one]
      _ = (-1 : ℂ) ^ (m + 1) := by rw [← pow_add, hadd]
      _ = -((-1 : ℂ) ^ m) := by rw [pow_succ, mul_neg_one]
  have hzpow :
      genA ^ (m + 1 - 2 * k) / genA = genA ^ ((m : ℤ) - 2 * (k : ℤ)) := by
    rw [← zpow_natCast genA (m + 1 - 2 * k), div_eq_mul_inv, ← zpow_neg_one,
      ← zpow_add₀ genA_ne_zero]
    congr 1
    omega
  have hnegA : (-genA) ^ (m + 1 - 2 * k) = -((-1 : ℂ) ^ m) * genA ^ (m + 1 - 2 * k) := by
    rw [neg_eq_neg_one_mul, mul_pow, hsign]
  rw [hnegA]
  calc
    -((m + 1 : ℂ) / (genA * (2 : ℂ) ^ m)) *
        ((m.choose k : ℂ) *
          (-((-1 : ℂ) ^ m) * genA ^ (m + 1 - 2 * k) / (Nat.factorial (m + 1 - 2 * k) : ℂ)))
      = ((-1 : ℂ) ^ m / (2 : ℂ) ^ m) *
          (((m : ℂ) + 1) * (m.choose k : ℂ) / (Nat.factorial (m + 1 - 2 * k) : ℂ) *
            (genA ^ (m + 1 - 2 * k) / genA)) := by ring
    _ = (-1 : ℂ) ^ m / 2 ^ m *
          (((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) / (Nat.factorial (m + 1 - 2 * k) : ℂ) *
            genA ^ ((m : ℤ) - 2 * (k : ℤ))) := by
        rw [hch, hzpow]

/-! ### Generating function identities and series evaluation -/

/-- O'Sullivan's generating function identity for the partition asymptotic coefficients $c_m$ on
the complex open unit disc `‖z‖ < 1`. -/
theorem hasSum_generatingFunction_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ (Real.sqrt 24 : ℂ) ^ m * (coeffC m : ℂ) * z ^ m)
      (Complex.exp (-(Real.pi : ℂ) / 6 * (z / ((1 - z ^ 2) ^ (1 / 2 : ℂ) + 1))) *
        ((1 - z ^ 2)⁻¹ - (6 / (Real.pi : ℂ)) * (z / (1 - z ^ 2) ^ (3 / 2 : ℂ)))) := by
  have hball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hts := Complex.hasSum_taylorSeries_on_ball differentiableOn_genFun hball
  have hterm :
      (fun m : ℕ ↦ (Nat.factorial m : ℂ)⁻¹ • (z - 0) ^ m • iteratedDeriv m genFun 0) =
        fun m : ℕ ↦ (Real.sqrt 24 : ℂ) ^ m * (coeffC m : ℂ) * z ^ m := by
    ext m
    have hm := coeff_genFun_taylorPS m
    rw [coeff_taylorPS] at hm
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, ← div_eq_inv_mul, hm]
    ring
  have hval :
      genFun z =
        Complex.exp (-(Real.pi : ℂ) / 6 * (z / ((1 - z ^ 2) ^ (1 / 2 : ℂ) + 1))) *
          ((1 - z ^ 2)⁻¹ - (6 / (Real.pi : ℂ)) * (z / (1 - z ^ 2) ^ (3 / 2 : ℂ))) := by
    rw [genFun, genW, genS, genA]
    have h1 : -((Real.pi : ℂ) / 6) * (z / (1 + (1 - z ^ 2) ^ (1 / 2 : ℂ))) =
        -(Real.pi : ℂ) / 6 * (z / ((1 - z ^ 2) ^ (1 / 2 : ℂ) + 1)) := by
      rw [add_comm 1]; ring
    have h2 : 1 / ((Real.pi : ℂ) / 6) * z * (1 - z ^ 2) ^ (-(3 / 2 : ℂ)) =
        6 / (Real.pi : ℂ) * (z / (1 - z ^ 2) ^ (3 / 2 : ℂ)) := by
      rw [Complex.cpow_neg, one_div_div, div_eq_mul_inv]
      ring
    rw [h1, h2]
  rwa [hterm, hval] at hts

/-- Real-variable generating function identity for the partition asymptotic coefficients $c_m$ on
`|z| < 1`. -/
theorem hasSum_generatingFunction_real {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ ↦ (Real.sqrt 24) ^ m * coeffC m * z ^ m)
      (Real.exp (-(Real.pi / 6) * (z / (Real.sqrt (1 - z ^ 2) + 1))) *
        ((1 - z ^ 2)⁻¹ - (6 / Real.pi) * (z / (Real.sqrt (1 - z ^ 2)) ^ 3))) := by
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hz
  have hC := hasSum_generatingFunction_complex hzC
  have h1_sub_nn : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have hsqrt_cast :
      ((Real.sqrt (1 - z ^ 2) : ℝ) : ℂ) = (1 - (z : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h1_sub_nn]
    push_cast
    rfl
  have hcube_cast :
      (((Real.sqrt (1 - z ^ 2)) ^ 3 : ℝ) : ℂ) = (1 - (z : ℂ) ^ 2) ^ (3 / 2 : ℂ) := by
    have hrpow : (Real.sqrt (1 - z ^ 2)) ^ 3 = (1 - z ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_ofNat (Real.sqrt (1 - z ^ 2)) 3, ← Real.rpow_div_two_eq_sqrt 3 h1_sub_nn]
    rw [hrpow, Complex.ofReal_cpow h1_sub_nn]
    push_cast
    norm_num
  have hcast_term :
      (fun m : ℕ ↦ (Real.sqrt 24 : ℂ) ^ m * (coeffC m : ℂ) * (z : ℂ) ^ m) =
        fun m : ℕ ↦ (((Real.sqrt 24) ^ m * coeffC m * z ^ m : ℝ) : ℂ) := by
    ext m
    push_cast
    rfl
  have hcast_rhs :
      Complex.exp (-(Real.pi : ℂ) / 6 * ((z : ℂ) / ((1 - (z : ℂ) ^ 2) ^ (1 / 2 : ℂ) + 1))) *
          ((1 - (z : ℂ) ^ 2)⁻¹ -
            (6 / (Real.pi : ℂ)) * ((z : ℂ) / (1 - (z : ℂ) ^ 2) ^ (3 / 2 : ℂ))) =
        ((Real.exp (-(Real.pi / 6) * (z / (Real.sqrt (1 - z ^ 2) + 1))) *
            ((1 - z ^ 2)⁻¹ - (6 / Real.pi) * (z / (Real.sqrt (1 - z ^ 2)) ^ 3)) : ℝ) : ℂ) := by
    rw [← hsqrt_cast, ← hcube_cast]
    push_cast
    simp only [neg_div]
  rw [hcast_term, hcast_rhs] at hC
  exact (RCLike.hasSum_ofReal (𝕜 := ℂ)).mp hC

/-- Closed-form evaluation (`HasSum`) of $\sum_{m=0}^\infty c_m / n^{m/2}$ for $n \ge 1$. -/
theorem hasSum_coeffC_div_rpow_eq {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ coeffC m / (n : ℝ) ^ ((m : ℝ) / 2))
      (((24 * (n : ℝ)) / ((24 * n - 1 : ℕ) : ℝ)) *
        Real.exp (Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) -
          Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
        (1 - 1 / (Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)))) := by
  let z : ℝ := 1 / Real.sqrt (24 * (n : ℝ))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h24n_pos : 0 < 24 * (n : ℝ) := by positivity
  have h24n_gt : 1 < 24 * (n : ℝ) := by linarith
  have hsqrt24n_gt : 1 < Real.sqrt (24 * (n : ℝ)) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num) h24n_gt
  have hz_pos : 0 < z := by positivity
  have hz_lt : |z| < 1 := by
    rw [abs_of_pos hz_pos, div_lt_one (by positivity)]
    exact hsqrt24n_gt
  have hgen := hasSum_generatingFunction_real hz_lt
  have hterm :
      (fun m : ℕ ↦ (Real.sqrt 24) ^ m * coeffC m * z ^ m) =
        fun m : ℕ ↦ coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) := by
    ext m
    have hrpow : (n : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ m := by
      rw [Real.rpow_div_two_eq_sqrt (m : ℝ) hn_pos.le, Real.rpow_natCast]
    have hsqrt_mul : Real.sqrt (24 * (n : ℝ)) = Real.sqrt 24 * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hsq24 : Real.sqrt 24 ≠ 0 := by positivity
    have hsqn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hfrac : Real.sqrt 24 * z = (Real.sqrt (n : ℝ))⁻¹ := by
      dsimp only [z]
      rw [hsqrt_mul]
      field_simp [hsq24, hsqn]
    calc
      (Real.sqrt 24) ^ m * coeffC m * z ^ m
        = coeffC m * (Real.sqrt 24 * z) ^ m := by rw [mul_pow]; ring
      _ = coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) := by
        rw [hfrac, hrpow, inv_pow, div_eq_mul_inv]
  let M : ℝ := ((24 * n - 1 : ℕ) : ℝ)
  have hM_eq : M = 24 * (n : ℝ) - 1 := by
    have h24n_ge : 1 ≤ 24 * n := by omega
    dsimp only [M]
    rw [Nat.cast_sub h24n_ge]
    push_cast
    ring
  have hM_pos : 0 < M := by rw [hM_eq]; linarith
  have hsq_24n : (Real.sqrt (24 * (n : ℝ))) ^ 2 = 24 * (n : ℝ) := Real.sq_sqrt h24n_pos.le
  have hsq_M : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
  have h1_sub : 1 - z ^ 2 = M / (24 * (n : ℝ)) := by
    dsimp only [z]
    rw [div_pow, one_pow, hsq_24n, hM_eq]
    field_simp [h24n_pos.ne']
  have hinv_sub : (1 - z ^ 2)⁻¹ = 24 * (n : ℝ) / M := by
    rw [h1_sub, inv_div]
  have hsqrt_1_sub : Real.sqrt (1 - z ^ 2) = Real.sqrt M / Real.sqrt (24 * (n : ℝ)) := by
    rw [h1_sub, Real.sqrt_div hM_pos.le]
  have hquot : z / (Real.sqrt (1 - z ^ 2) + 1) = Real.sqrt (24 * (n : ℝ)) - Real.sqrt M := by
    have hden_pos : 0 < Real.sqrt (1 - z ^ 2) + 1 := by positivity
    rw [div_eq_iff hden_pos.ne']
    dsimp only [z]
    rw [hsqrt_1_sub]
    have hsq24n_pos : 0 < Real.sqrt (24 * (n : ℝ)) := by positivity
    field_simp [hsq24n_pos.ne']
    linear_combination -hsq_24n + hsq_M + hM_eq
  have h6 : Real.sqrt (24 * (n : ℝ)) = 6 * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [show 24 * (n : ℝ) = 6 ^ 2 * (2 * (n : ℝ) / 3) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hexp_arg :
      -(Real.pi / 6) * (z / (Real.sqrt (1 - z ^ 2) + 1)) =
        Real.pi / 6 * Real.sqrt M - Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [hquot, h6]
    ring
  have hfac :
      (1 - z ^ 2)⁻¹ - (6 / Real.pi) * (z / (Real.sqrt (1 - z ^ 2)) ^ 3) =
        (24 * (n : ℝ) / M) * (1 - 1 / (Real.pi / 6 * Real.sqrt M)) := by
    rw [hinv_sub, hsqrt_1_sub]
    have hcube_M : (Real.sqrt M) ^ 3 = M * Real.sqrt M := by
      rw [pow_succ, hsq_M, mul_comm]
    have hcube_24n :
        (Real.sqrt (24 * (n : ℝ))) ^ 3 =
          (24 * (n : ℝ)) * Real.sqrt (24 * (n : ℝ)) := by
      rw [pow_succ, hsq_24n, mul_comm]
    have hsqM_ne : Real.sqrt M ≠ 0 := by positivity
    have hsq24n_ne : Real.sqrt (24 * (n : ℝ)) ≠ 0 := by positivity
    dsimp only [z]
    rw [div_pow, hcube_M, hcube_24n]
    field_simp [Real.pi_ne_zero, hM_pos.ne', h24n_pos.ne', hsqM_ne, hsq24n_ne]
  have hrhs :
      Real.exp (-(Real.pi / 6) * (z / (Real.sqrt (1 - z ^ 2) + 1))) *
          ((1 - z ^ 2)⁻¹ - (6 / Real.pi) * (z / (Real.sqrt (1 - z ^ 2)) ^ 3)) =
        ((24 * (n : ℝ)) / M) *
          Real.exp (Real.pi / 6 * Real.sqrt M - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          (1 - 1 / (Real.pi / 6 * Real.sqrt M)) := by
    rw [hexp_arg, hfac]
    ring
  rwa [hterm, hrhs] at hgen

/-- Convergence of the infinite partition asymptotic series $\sum_{m=0}^\infty c_m / n^{m/2}$
for all $n \ge 1$. -/
theorem summable_coeffC_div_rpow {n : ℕ} (hn : 1 ≤ n) :
    Summable fun m : ℕ ↦ coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) :=
  (hasSum_coeffC_div_rpow_eq hn).summable

/-- Closed-form evaluation of $\sum_{m=0}^\infty c_m / n^{m/2}$ for all $n \ge 1$. -/
theorem tsum_coeffC_div_rpow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) =
      ((24 * (n : ℝ)) / ((24 * n - 1 : ℕ) : ℝ)) *
        Real.exp (Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) -
          Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
        (1 - 1 / (Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))) :=
  (hasSum_coeffC_div_rpow_eq hn).tsum_eq

end Papers.arxiv_2402_07115

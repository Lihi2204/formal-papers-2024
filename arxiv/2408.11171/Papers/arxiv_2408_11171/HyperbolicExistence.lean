module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP
public import Papers.arxiv_2408_11171.HyperbolicUniqueness
public import Papers.arxiv_2408_11171.Hyperbolic

import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.BromwichParam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Delay PDE: Existence, Benchmark, and `\label{eq_14}` Counterexample

This module constructs explicit classical solutions via Bromwich inversion for Section 3 of
`arXiv:2408.11171v2` in Lean with standard axioms, proving non-vacuity of `IsHyperbolicDNWRSeq`
and `IsHyperbolicNNWRSeq`, instantiating the Section 5.2 wave benchmark, and establishing the
`\label{eq_14}` literal-sign counterexample.

## Main declarations

* `exists_hyperbolic_dirichlet_left_sol`, `exists_nontrivial_hyperbolic_dnwr_seq`,
  `exists_nontrivial_hyperbolic_nnwr_seq`, `hyperbolic_benchmark_dnwr`,
  `hyperbolic_benchmark_nnwr`
* `hyperbolic_nnwr_literal_stationary`, `hyperbolic_nnwr_literal_not_convergent`

## Source correspondence

* `templateArxiv.tex`: Section 3.2, Section 5.2.

## Formalization notes

* In `\label{eq_14}`, the printed Neumann subproblem writes `∂_x φ_i^k = ∂_x e_1^k - ∂_x e_2^k`
  along `{x = 0}` for both `i = 1, 2`, whereas the proof uses the outward-normal sign on `Ω_2`,
  `-∂_x φ_2^k(0, t) = ∂_x e_1^k(0, t) - ∂_x e_2^k(0, t)`. Under the literal printed sign,
  `hyperbolic_nnwr_literal_stationary` and `hyperbolic_nnwr_literal_not_convergent` prove that
  the interface error remains constant (`h k 3 = h 0 3 > 0`) for all `θ ∈ (0, 1 / 2)`; see
  `Papers/arxiv_2408_11171/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff
/-! ### 3. Non-Vacuous Classical Existence via Bromwich Inversion & Benchmark -/

private lemma hyperbolic_q_bounds {lam τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : |lam| + 2 ≤ z.re) :
    z ≠ 0 ∧
    1 / 2 ≤ (1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2).re ∧
    1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 ∈ Complex.slitPlane ∧
    ‖1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2‖ ≤ 3 / 2 ∧
    Real.sqrt (1 / 2) ≤
      ((1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ ((1 : ℂ) / 2)).re ∧
    3 / 2 ≤ ‖(1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ ((1 : ℂ) / 2) + 1‖ := by
  have hz_re2 : 2 ≤ z.re := le_trans (by linarith [abs_nonneg lam]) hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith
  have hnorm_z : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hz2_lb : 2 * (|lam| + 2) ≤ ‖z‖ ^ 2 := by
    nlinarith [hz, hnorm_z]
  have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hτ.le, hz_re2])
  have hterm_le : ‖(lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2‖ < 1 / 2 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hnum : |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ |lam| :=
      mul_le_of_le_one_right (abs_nonneg lam) hexp_le
    have hden_pos : 0 < ‖z‖ ^ 2 := by nlinarith [hz2_lb, abs_nonneg lam]
    calc |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ / ‖z‖ ^ 2
        ≤ |lam| / (2 * (|lam| + 2)) := div_le_div₀ (abs_nonneg lam) hnum (by positivity) hz2_lb
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg lam]
  set q : ℂ := 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2
  have hq_re : 1 / 2 ≤ q.re := by
    have hre : (1 - q).re ≤ ‖1 - q‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hsub : 1 - q = (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 := by dsimp [q]; ring
    have hre_sub : (1 - q).re = 1 - q.re := by simp only [Complex.sub_re, Complex.one_re]
    have hnorm_sub : ‖1 - q‖ = ‖(lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2‖ :=
      congrArg norm hsub
    linarith [hterm_le, hre_sub, hnorm_sub]
  have hq_slit : q ∈ Complex.slitPlane := Or.inl (by linarith)
  have hq_norm : ‖q‖ ≤ 3 / 2 := by
    calc ‖q‖ ≤ ‖(1 : ℂ)‖ + ‖(lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith [hterm_le]
      _ = 3 / 2 := by norm_num
  have hr_re : Real.sqrt (1 / 2) ≤ (q ^ ((1 : ℂ) / 2)).re := by
    rw [Complex.re_cpow_half_eq_sqrt hq_slit]
    exact Real.sqrt_le_sqrt (by linarith [Complex.abs_re_le_norm q, le_abs_self q.re, hq_re])
  have hr_norm : 3 / 2 ≤ ‖q ^ ((1 : ℂ) / 2) + 1‖ := by
    have hre_ge : 3 / 2 ≤ (q ^ ((1 : ℂ) / 2) + 1).re := by
      have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 2) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hadd : (q ^ ((1 : ℂ) / 2) + 1).re = (q ^ ((1 : ℂ) / 2)).re + 1 := by
        simp only [Complex.add_re, Complex.one_re]
      rw [hadd]
      linarith [hr_re, hsqrt]
    exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ⟨hz_ne, hq_re, hq_slit, hq_norm, hr_re, hr_norm⟩

private lemma hyperbolicDispersion_approx {c lam τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {z : ℂ}
    (hz : |lam| + 2 ≤ z.re) :
    ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ ≤ 1 / c ∧
    (z.re - 1) / c ≤ (hyperbolicDispersion c lam τ z).re ∧
    (hyperbolicDispersion c lam τ z).re ≤ (z.re + 1) / c ∧
    1 / c ≤ (hyperbolicDispersion c lam τ z).re := by
  obtain ⟨hz_ne, _, hq_slit, _, _, hr_norm⟩ := hyperbolic_q_bounds hτ hz
  set q : ℂ := 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2
  set r : ℂ := q ^ ((1 : ℂ) / 2)
  have hr1_ne : r + 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr_norm)
  have hsq : r ^ 2 = q := Complex.cpow_half_sq q
  have hr_sub : r - 1 = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / (z ^ 2 * (r + 1)) := by
    have hdiff : (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
    rw [hsq] at hdiff
    have hq1 : q - 1 = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / z ^ 2 := by dsimp [q]; ring
    rw [hq1] at hdiff
    have hprod : (r - 1) * (z ^ 2 * (r + 1)) = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) := by
      calc (r - 1) * (z ^ 2 * (r + 1)) = ((r - 1) * (r + 1)) * z ^ 2 := by ring
        _ = (-((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / z ^ 2) * z ^ 2 := by rw [hdiff]
        _ = -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) := by
            field_simp [pow_ne_zero 2 hz_ne]
    exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hz_ne) hr1_ne) hprod
  have hω_sub : hyperbolicDispersion c lam τ z - z / (c : ℂ) =
      -((lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) / ((c : ℂ) * z * (r + 1)) := by
    rw [hyperbolicDispersion_apply]
    change (z / (c : ℂ)) * r - z / (c : ℂ) = _
    rw [show (z / (c : ℂ)) * r - z / (c : ℂ) = (z / (c : ℂ)) * (r - 1) by ring, hr_sub]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne', hz_ne, hr1_ne]
  have hz_re2 : 2 ≤ z.re := le_trans (by linarith [abs_nonneg lam]) hz
  have hnorm_z : |lam| + 2 ≤ ‖z‖ := hz.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hτ.le, hz_re2])
  have hdiff_le : ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ ≤ 1 / c := by
    rw [hω_sub, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc]
    have hnum : |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ |lam| :=
      mul_le_of_le_one_right (abs_nonneg lam) hexp_le
    have hden : c * (|lam| + 2) * (3 / 2) ≤ c * ‖z‖ * ‖r + 1‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm_z hc.le) hr_norm (by norm_num) (by positivity)
    calc |lam| * ‖Complex.exp (-(τ : ℂ) * z)‖ / (c * ‖z‖ * ‖r + 1‖)
        ≤ |lam| / (c * (|lam| + 2) * (3 / 2)) :=
          div_le_div₀ (abs_nonneg lam) hnum (by positivity) hden
      _ ≤ 1 / c := by
          rw [div_le_div_iff₀ (by positivity) hc]
          nlinarith [abs_nonneg lam]
  have hre_sub : |(hyperbolicDispersion c lam τ z).re - z.re / c| ≤ 1 / c := by
    calc |(hyperbolicDispersion c lam τ z).re - z.re / c|
        = |(hyperbolicDispersion c lam τ z - z / (c : ℂ)).re| := by
          simp [Complex.sub_re, Complex.div_ofReal_re]
      _ ≤ ‖hyperbolicDispersion c lam τ z - z / (c : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / c := hdiff_le
  have hre_lb : (z.re - 1) / c ≤ (hyperbolicDispersion c lam τ z).re := by
    have := (abs_le.mp hre_sub).1
    linarith [show (z.re - 1) / c = z.re / c - 1 / c by ring]
  have hre_ub : (hyperbolicDispersion c lam τ z).re ≤ (z.re + 1) / c := by
    have := (abs_le.mp hre_sub).2
    linarith [show (z.re + 1) / c = z.re / c + 1 / c by ring]
  have hre_pos : 1 / c ≤ (hyperbolicDispersion c lam τ z).re :=
    (div_le_div_of_nonneg_right (by linarith [hz_re2]) hc.le).trans hre_lb
  exact ⟨hdiff_le, hre_lb, hre_ub, hre_pos⟩

private lemma hasHalfPlaneDecay_intervalDirichletLeft_wave {a c lam τ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hτ : 0 < τ) (x : ℝ) (hx : x ∈ Icc (-a) 0) :
    HasHalfPlaneDecay (|lam| + 2) 2
      (fun z : ℂ ↦ intervalDirichletLeft a (hyperbolicDispersion c lam τ z)
        (bromwichOrder7Hat 0 z) x) := by
  have h_ω_diff : DifferentiableOn ℂ (hyperbolicDispersion c lam τ) {z : ℂ | |lam| + 2 < z.re} := by
    intro z hz
    obtain ⟨hz_ne, _, hq_slit, _, _, _⟩ := hyperbolic_q_bounds hτ (mem_ofPred_eq.mp hz).le
    exact (differentiableAt_hyperbolicDispersion c lam τ hz_ne hq_slit).differentiableWithinAt
  have h_hat_diff : DifferentiableOn ℂ (bromwichOrder7Hat 0) {z : ℂ | |lam| + 2 < z.re} :=
    ((hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by linarith [abs_nonneg lam] : -((0 : ℝ) + 1 / 2) ≤ |lam| + 2)).1
  have h_sinh_ne : ∀ z : ℂ, |lam| + 2 ≤ z.re →
      Complex.sinh (hyperbolicDispersion c lam τ z * a) ≠ 0 := by
    intro z hz
    have hre := (hyperbolicDispersion_approx hc hτ hz).2.2.2
    refine Complex.sinh_ne_zero_of_re_pos ?_
    rw [Complex.re_mul_ofReal]
    exact mul_pos (lt_of_lt_of_le (by positivity) hre) ha
  have h_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ intervalDirichletLeft a (hyperbolicDispersion c lam τ z)
        (bromwichOrder7Hat 0 z) x)
      {z : ℂ | |lam| + 2 < z.re} := by
    intro z hz
    simp only [intervalDirichletLeft_apply]
    have hωz := h_ω_diff z hz
    have hhatz := h_hat_diff z hz
    have hnum : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ bromwichOrder7Hat 0 w *
          Complex.sinh (hyperbolicDispersion c lam τ w * (x + a)))
        {w : ℂ | |lam| + 2 < w.re} z :=
      hhatz.mul ((hωz.mul_const ((x : ℂ) + a)).csinh)
    have hden : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ Complex.sinh (hyperbolicDispersion c lam τ w * a))
        {w : ℂ | |lam| + 2 < w.re} z :=
      (hωz.mul_const (a : ℂ)).csinh
    exact hnum.div hden (h_sinh_ne z (mem_ofPred_eq.mp hz).le)
  refine ⟨h_diff, fun σ₁ hσ₁ ↦ ?_⟩
  have hhat_decay := (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
    (by linarith [abs_nonneg lam] : -((0 : ℝ) + 1 / 2) ≤ |lam| + 2)
  obtain ⟨C₀, hC₀, hhat_bd⟩ := hhat_decay.2 σ₁ hσ₁
  have hδ : 0 < a / c := div_pos ha hc
  let B : ℝ := 2 / (1 - Real.exp (-2 * (a / c)))
  have hB : 0 ≤ B := by
    have hpos : 0 < 1 - Real.exp (-2 * (a / c)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  refine ⟨C₀ * B, mul_nonneg hC₀ hB, fun z hz ↦ ?_⟩
  have hz_ge : |lam| + 2 ≤ z.re := hσ₁.le.trans hz
  have hre_ω : 1 / c ≤ (hyperbolicDispersion c lam τ z).re :=
    (hyperbolicDispersion_approx hc hτ hz_ge).2.2.2
  have hre_ζ : a / c ≤ (hyperbolicDispersion c lam τ z).re * a := by
    calc a / c = (1 / c) * a := by ring
      _ ≤ (hyperbolicDispersion c lam τ z).re * a := mul_le_mul_of_nonneg_right hre_ω ha.le
  have hratio : ‖Complex.sinh (hyperbolicDispersion c lam τ z * ((x : ℂ) + a)) /
      Complex.sinh (hyperbolicDispersion c lam τ z * a)‖ ≤ B := by
    rw [show ((x : ℂ) + a) = ((x + a : ℝ) : ℂ) by push_cast; rfl]
    have hle := Complex.norm_sinh_div_sinh_le_of_re_ge (x := x + a) hδ (by linarith [hx.1])
      (by linarith [hx.2]) hre_ζ
    have hexp1 : Real.exp (-((hyperbolicDispersion c lam τ z).re * (a - (x + a)))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hω_nn : 0 ≤ (hyperbolicDispersion c lam τ z).re := le_trans (by positivity) hre_ω
      nlinarith [hx.2]
    exact hle.trans (mul_le_of_le_one_right hB hexp1)
  dsimp only
  rw [intervalDirichletLeft_apply, mul_div_assoc, norm_mul]
  have hbd := hhat_bd z hz
  have hdiv : C₀ / (1 + ‖z‖) ^ (5 + 2) * B ≤ (C₀ * B) / (1 + ‖z‖) ^ (2 + 2) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (mul_nonneg hC₀ hB) (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num)
  exact (mul_le_mul hbd hratio (norm_nonneg _) (by positivity)).trans hdiv

private lemma hasParamVerticalDecay_wave {a c lam τ : ℝ} (ha : 0 < a) (hc : 0 < c) (hτ : 0 < τ) :
    let σ : ℝ := |lam| + 3
    let F : ℂ → ℝ → ℂ := fun z x ↦
      intervalDirichletLeft a (hyperbolicDispersion c lam τ z) (bromwichOrder7Hat 0 z) x
    HasParamVerticalDecay σ Set.univ 2 F := by
  intro σ F
  let disp : ℂ → ℂ := hyperbolicDispersion c lam τ
  have hσ_ge : |lam| + 2 ≤ σ := by dsimp [σ]; linarith
  have hω_bounds : ∀ y : ℝ,
      1 / c ≤ (disp ((σ : ℂ) + (y : ℂ) * Complex.I)).re ∧
      (disp ((σ : ℂ) + (y : ℂ) * Complex.I)).re ≤ (σ + 1) / c ∧
      ‖disp ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (‖(σ : ℂ) + (y : ℂ) * Complex.I‖ + 1) / c := by
    intro y
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hz_re_eq : z.re = σ := by simp [z]
    have hz_re : |lam| + 2 ≤ z.re := hz_re_eq ▸ hσ_ge
    obtain ⟨hdiff, _, hub, hlb⟩ := hyperbolicDispersion_approx hc hτ hz_re
    have hub' : (disp z).re ≤ (σ + 1) / c := hz_re_eq ▸ hub
    have hnorm : ‖disp z‖ ≤ (‖z‖ + 1) / c := by
      have hadd : disp z = (disp z - z / (c : ℂ)) + z / (c : ℂ) := by ring
      calc ‖disp z‖ = ‖(disp z - z / (c : ℂ)) + z / (c : ℂ)‖ := by rw [← hadd]
        _ ≤ ‖disp z - z / (c : ℂ)‖ + ‖z / (c : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / c + ‖z‖ / c := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]; linarith
        _ = (‖z‖ + 1) / c := by ring
    exact ⟨hlb, hub', hnorm⟩
  have hcd : ∀ y : ℝ, ContDiff ℝ ⊤ (F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ disp z * ((x : ℂ) + (a : ℂ))) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff).add contDiff_const)
    have hsinh : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.sinh (disp z * ((x : ℂ) + (a : ℂ)))) := by
      have hcs : ContDiff ℝ ⊤ (Complex.sinh : ℂ → ℂ) :=
        Complex.contDiff_sinh.restrict_scalars ℝ
      exact hcs.comp harg
    have hmul : ContDiff ℝ ⊤ (fun x : ℝ ↦ bromwichOrder7Hat 0 z *
        Complex.sinh (disp z * ((x : ℂ) + (a : ℂ)))) :=
      contDiff_const.mul hsinh
    have hdiv := hmul.div_const (Complex.sinh (disp z * a))
    have heqF : (fun x : ℝ ↦
        bromwichOrder7Hat 0 z * Complex.sinh (disp z * ((x : ℂ) + (a : ℂ))) /
          Complex.sinh (disp z * a)) = F z := by
      ext x; simp [F, disp, intervalDirichletLeft_apply]
    rwa [heqF] at hdiv
  refine (hasParamVerticalDecay_iff.mpr ?_)
  refine ⟨fun y ↦ ((hcd y).of_le (le_top : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn, fun x _ ↦ ?_,
      fun x₀ _ ↦ ?_⟩
  · have h_cont_y : Continuous (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) x) := by
      have h_ω_cont : Continuous (fun y : ℝ ↦ disp ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
        refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
        have hz_re' : |lam| + 2 ≤ z.re := by
          have hzre : z.re = σ := by simp [z]
          rw [hzre]; exact hσ_ge
        obtain ⟨hz_ne, _, hq_slit, _, _, _⟩ := hyperbolic_q_bounds hτ hz_re'
        have hd : ContinuousAt disp z :=
          (differentiableAt_hyperbolicDispersion c lam τ hz_ne hq_slit).continuousAt
        have hline : ContinuousAt (fun r : ℝ ↦ (σ : ℂ) + (r : ℂ) * Complex.I) y :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ContinuousAt.comp hd hline
      have h_hat_cont : Continuous (fun y : ℝ ↦
          bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
        refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
        have hz_mem : z ∈ {w : ℂ | -((0 : ℝ) + 1 / 2) < w.re} := by
          simp only [mem_ofPred_eq, z, σ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          linarith [abs_nonneg lam]
        have hopen : IsOpen {w : ℂ | -((0 : ℝ) + 1 / 2) < w.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hd : ContinuousAt (bromwichOrder7Hat 0) z :=
          ((hasHalfPlaneDecay_bromwichOrder7Hat 0).1.differentiableAt
            (hopen.mem_nhds hz_mem)).continuousAt
        have hline : ContinuousAt (fun r : ℝ ↦ (σ : ℂ) + (r : ℂ) * Complex.I) y :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ContinuousAt.comp (g := bromwichOrder7Hat 0)
          (f := fun r : ℝ ↦ (σ : ℂ) + (r : ℂ) * Complex.I) hd hline
      have h_sinh_ne : ∀ y : ℝ, Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a) ≠ 0 := by
        intro y
        have hre := (hω_bounds y).1
        refine Complex.sinh_ne_zero_of_re_pos ?_
        rw [Complex.re_mul_ofReal]
        exact mul_pos (lt_of_lt_of_le (by positivity) hre) ha
      simp_rw [F, intervalDirichletLeft_apply]
      exact (h_hat_cont.mul (Complex.continuous_sinh.comp (h_ω_cont.mul continuous_const))).div
        (Complex.continuous_sinh.comp (h_ω_cont.mul continuous_const)) h_sinh_ne
    exact h_cont_y.aestronglyMeasurable
  · refine ⟨Ioo (x₀ - 1) (x₀ + 1), Ioo_mem_nhds (by linarith) (by linarith), subset_univ _,
      fun j k hjk ↦ ?_⟩
    have hhat_decay := (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by linarith [abs_nonneg lam] : -((0 : ℝ) + 1 / 2) ≤ |lam| + 2)
    obtain ⟨C₀, hC₀, hhat_bd⟩ := hhat_decay.2 σ (by dsimp [σ]; linarith)
    let L : ℝ := max (|x₀| + 1 + a) 0
    let A_x : ℝ := Real.exp (((σ + 1) / c) * L)
    let C_d : ℝ := 2 / (Real.exp (a / c) * (1 - Real.exp (-2 * (a / c))))
    have h_sinh_lb : ∀ y : ℝ,
        1 / C_d ≤ ‖Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a)‖ := by
      intro y
      have hre := (hω_bounds y).1
      have hre_ζ : a / c ≤ (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a).re := by
        rw [Complex.re_mul_ofReal]; calc a / c = (1 / c) * a := by ring
          _ ≤ (disp ((σ : ℂ) + (y : ℂ) * Complex.I)).re * a := mul_le_mul_of_nonneg_right hre ha.le
      have hpos1 : 0 < 1 - Real.exp (-2 * (a / c)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [div_pos ha hc]))
      have h_ge : Real.exp (a / c) * (1 - Real.exp (-2 * (a / c))) / 2 ≤
          ‖Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a)‖ := by
        have htri := norm_sub_norm_le (Complex.exp (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a))
          (Complex.exp (-(disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a)))
        have heq2 : Complex.exp (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a) -
            Complex.exp (-(disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a)) =
            2 * Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a) := by
          rw [Complex.sinh]; ring
        rw [heq2, norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.norm_exp,
          Complex.neg_re] at htri
        set r := (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a).re
        have hexp_eq : Real.exp r - Real.exp (-r) = Real.exp r * (1 - Real.exp (-2 * r)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h1 : Real.exp (a / c) * (1 - Real.exp (-2 * (a / c))) ≤
            Real.exp r * (1 - Real.exp (-2 * r)) := by
          refine mul_le_mul (Real.exp_le_exp.mpr hre_ζ) ?_ hpos1.le (Real.exp_pos _).le
          linarith [Real.exp_le_exp.mpr (by linarith : -2 * r ≤ -2 * (a / c))]
        linarith
      calc 1 / C_d = Real.exp (a / c) * (1 - Real.exp (-2 * (a / c))) / 2 := by
            dsimp [C_d]; field_simp [hpos1.ne', (Real.exp_pos (a / c)).ne']
        _ ≤ ‖Complex.sinh (disp ((σ : ℂ) + (y : ℂ) * Complex.I) * a)‖ := h_ge
    have h_deriv_bd : ∀ (k' : ℕ) (y x : ℝ), x ∈ Ioo (x₀ - 1) (x₀ + 1) →
        ‖iteratedDeriv k' (F ((σ : ℂ) + (y : ℂ) * Complex.I)) x‖ ≤
          ‖bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖disp ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ^ k' * (A_x * C_d) := by
      intro k' y x hx
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have h_id_deriv : ∀ n : ℕ, ∀ u : ℝ,
          iteratedDeriv n (F z) u =
            if Even n then
              bromwichOrder7Hat 0 z * disp z ^ n * Complex.sinh (disp z * ((u : ℂ) + a)) /
                Complex.sinh (disp z * a)
            else
              bromwichOrder7Hat 0 z * disp z ^ n * Complex.cosh (disp z * ((u : ℂ) + a)) /
                Complex.sinh (disp z * a) := by
        intro n
        induction n with
        | zero =>
          intro u
          dsimp [F, disp]
          rw [iteratedDeriv_zero, intervalDirichletLeft_apply, pow_zero, mul_one]
        | succ n ihn =>
          intro u
          rw [iteratedDeriv_succ]
          have hfun : iteratedDeriv n (F z) = fun v : ℝ ↦
              if Even n then
                bromwichOrder7Hat 0 z * disp z ^ n * Complex.sinh (disp z * ((v : ℂ) + a)) /
                  Complex.sinh (disp z * a)
              else
                bromwichOrder7Hat 0 z * disp z ^ n * Complex.cosh (disp z * ((v : ℂ) + a)) /
                  Complex.sinh (disp z * a) := funext fun v ↦ ihn v
          rw [hfun]
          by_cases hev : Even n
          · have hnot : ¬ Even (n + 1) := by simp [Nat.even_add_one, hev]
            simp only [hev, ↓reduceIte, hnot]
            have hder : HasDerivAt (fun v : ℝ ↦
                bromwichOrder7Hat 0 z * disp z ^ n * Complex.sinh (disp z * ((v : ℂ) + a)) /
                  Complex.sinh (disp z * a))
                (bromwichOrder7Hat 0 z * disp z ^ (n + 1) *
                  Complex.cosh (disp z * ((u : ℂ) + a)) / Complex.sinh (disp z * a)) u := by
              have harg_c : HasDerivAt (fun v : ℂ ↦ disp z * (v + (a : ℂ))) (disp z * 1) (u : ℂ) :=
                ((hasDerivAt_id' (u : ℂ)).add_const (a : ℂ)).const_mul (disp z)
              have hsinh_c := harg_c.csinh
              have hc1 : HasDerivAt (fun v : ℂ ↦
                  bromwichOrder7Hat 0 z * disp z ^ n * Complex.sinh (disp z * (v + a)) /
                    Complex.sinh (disp z * a))
                  (bromwichOrder7Hat 0 z * disp z ^ n *
                    (Complex.cosh (disp z * ((u : ℂ) + a)) * (disp z * 1)) /
                    Complex.sinh (disp z * a)) (u : ℂ) :=
                (hsinh_c.const_mul (bromwichOrder7Hat 0 z * disp z ^ n)).div_const
                  (Complex.sinh (disp z * a))
              exact hc1.comp_ofReal.congr_deriv (by rw [pow_succ]; ring)
            exact hder.deriv
          · have hev' : Even (n + 1) := by simp [Nat.even_add_one, hev]
            simp only [hev, ↓reduceIte, hev']
            have hder : HasDerivAt (fun v : ℝ ↦
                bromwichOrder7Hat 0 z * disp z ^ n * Complex.cosh (disp z * ((v : ℂ) + a)) /
                  Complex.sinh (disp z * a))
                (bromwichOrder7Hat 0 z * disp z ^ (n + 1) *
                  Complex.sinh (disp z * ((u : ℂ) + a)) / Complex.sinh (disp z * a)) u := by
              have harg_c : HasDerivAt (fun v : ℂ ↦ disp z * (v + (a : ℂ))) (disp z * 1) (u : ℂ) :=
                ((hasDerivAt_id' (u : ℂ)).add_const (a : ℂ)).const_mul (disp z)
              have hcosh_c := harg_c.ccosh
              have hc1 : HasDerivAt (fun v : ℂ ↦
                  bromwichOrder7Hat 0 z * disp z ^ n * Complex.cosh (disp z * (v + a)) /
                    Complex.sinh (disp z * a))
                  (bromwichOrder7Hat 0 z * disp z ^ n *
                    (Complex.sinh (disp z * ((u : ℂ) + a)) * (disp z * 1)) /
                    Complex.sinh (disp z * a)) (u : ℂ) :=
                (hcosh_c.const_mul (bromwichOrder7Hat 0 z * disp z ^ n)).div_const
                  (Complex.sinh (disp z * a))
              exact hc1.comp_ofReal.congr_deriv (by rw [pow_succ]; ring)
            exact hder.deriv
      have harg_bd : |(disp z * ((x : ℂ) + a)).re| ≤ ((σ + 1) / c) * L := by
        rw [← Complex.ofReal_add, Complex.re_mul_ofReal, abs_mul,
          abs_of_pos (lt_of_lt_of_le (by positivity) (hω_bounds y).1)]
        have hxa : |x + a| ≤ L := by
          have h1 : |x| ≤ |x₀| + 1 := by
            have hx_abs : |x - x₀| < 1 :=
              abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
            have hle : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
            linarith
          calc |x + a| ≤ |x| + |a| := abs_add_le _ _
            _ = |x| + a := by rw [abs_of_pos ha]
            _ ≤ |x₀| + 1 + a := by linarith
            _ ≤ L := le_max_left _ _
        exact mul_le_mul (hω_bounds y).2.1 hxa (abs_nonneg _) (by positivity)
      have h_hyp_bd :
          ‖Complex.sinh (disp z * ((x : ℂ) + a))‖ ≤ A_x ∧
          ‖Complex.cosh (disp z * ((x : ℂ) + a))‖ ≤ A_x := by
        have h1 : ‖Complex.exp (disp z * ((x : ℂ) + a))‖ ≤ A_x := by
          rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans harg_bd)
        have h2 : ‖Complex.exp (-(disp z * ((x : ℂ) + a)))‖ ≤ A_x := by
          rw [Complex.norm_exp, Complex.neg_re]
          exact Real.exp_le_exp.mpr ((neg_le_abs _).trans harg_bd)
        constructor
        · rw [Complex.sinh, norm_div, Complex.norm_ofNat]
          linarith [norm_sub_le (Complex.exp (disp z * ((x : ℂ) + a)))
            (Complex.exp (-(disp z * ((x : ℂ) + a))))]
        · rw [Complex.cosh, norm_div, Complex.norm_ofNat]
          linarith [norm_add_le (Complex.exp (disp z * ((x : ℂ) + a)))
            (Complex.exp (-(disp z * ((x : ℂ) + a))))]
      have h_den_pos : 0 < ‖Complex.sinh (disp z * a)‖ := by
        have hpos1 : 0 < 1 - Real.exp (-2 * (a / c)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [div_pos ha hc]))
        have hC_pos : 0 < 1 / C_d := by dsimp [C_d]; positivity
        exact lt_of_lt_of_le hC_pos (h_sinh_lb y)
      have h_inv_bd : (‖Complex.sinh (disp z * a)‖)⁻¹ ≤ C_d := by
        have hpos1 : 0 < 1 - Real.exp (-2 * (a / c)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [div_pos ha hc]))
        have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
        have hle := h_sinh_lb y
        rw [one_div] at hle
        exact inv_anti₀ (inv_pos.mpr hCd_pos) hle |>.trans_eq (inv_inv C_d)
      rw [h_id_deriv k' x]
      split_ifs
      · rw [norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
        calc ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * ‖Complex.sinh (disp z * ((x : ℂ) + a))‖ *
              (‖Complex.sinh (disp z * a)‖)⁻¹
            ≤ ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * A_x * C_d := by gcongr; exact h_hyp_bd.1
          _ = ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * (A_x * C_d) := by ring
      · rw [norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
        calc ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * ‖Complex.cosh (disp z * ((x : ℂ) + a))‖ *
              (‖Complex.sinh (disp z * a)‖)⁻¹
            ≤ ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * A_x * C_d := by gcongr; exact h_hyp_bd.2
          _ = ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k' * (A_x * C_d) := by ring
    let K_jk : ℝ := C₀ * ((1 / c) ^ k * (A_x * C_d))
    have hK_pos : 0 ≤ K_jk := by
      have : 0 ≤ A_x := (Real.exp_pos _).le
      have hCd_nn : 0 ≤ C_d := by
        have hpos1 : 0 < 1 - Real.exp (-2 * (a / c)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [div_pos ha hc]))
        dsimp [C_d]; positivity
      positivity
    refine ⟨K_jk, hK_pos, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hbd_k := h_deriv_bd k y x hx
    have hz_re_eq' : σ ≤ z.re := by simp [z]
    have hbd_hat := hhat_bd z hz_re_eq'
    have hω_norm : ‖disp z‖ ≤ (1 + ‖z‖) / c := by
      have := (hω_bounds y).2.2
      linarith [show (‖z‖ + 1) / c = (1 + ‖z‖) / c by ring]
    have h1y_sq : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      have him : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
      calc 1 + y ^ 2 = 1 + |y| ^ 2 := by rw [sq_abs]
        _ ≤ 1 + 2 * |y| + |y| ^ 2 := by linarith [abs_nonneg y]
        _ = (1 + |y|) ^ 2 := by ring
        _ ≤ (1 + ‖z‖) ^ 2 := by gcongr
    have h1z_pow : (1 + ‖z‖) ^ (j + k + 2) ≤ (1 + ‖z‖) ^ (5 + 2) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ j * ‖iteratedDeriv k (F z) x‖
        ≤ (1 + ‖z‖) ^ j * (‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k * (A_x * C_d)) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (by linarith) j) hbd_k
            (norm_nonneg _) (by positivity)
      _ ≤ (1 + ‖z‖) ^ j * ((C₀ / (1 + ‖z‖) ^ (5 + 2)) * ((1 + ‖z‖) / c) ^ k * (A_x * C_d)) := by
          have hpow_c : ‖disp z‖ ^ k ≤ ((1 + ‖z‖) / c) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) hω_norm k
          have h1z_pos : 0 ≤ (1 + ‖z‖) ^ j := by positivity
          have hAd_nn : 0 ≤ A_x * C_d := by
            have hpos1 : 0 < 1 - Real.exp (-2 * (a / c)) :=
              sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [div_pos ha hc]))
            have hCd_nn : 0 ≤ C_d := by dsimp [C_d]; positivity
            exact mul_nonneg (Real.exp_pos _).le hCd_nn
          have hmul_inner : ‖bromwichOrder7Hat 0 z‖ * ‖disp z‖ ^ k ≤
              (C₀ / (1 + ‖z‖) ^ (5 + 2)) * ((1 + ‖z‖) / c) ^ k :=
            mul_le_mul hbd_hat hpow_c (pow_nonneg (norm_nonneg _) k)
              (div_nonneg hC₀ (by positivity))
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmul_inner hAd_nn) h1z_pos
      _ = K_jk * ((1 + ‖z‖) ^ (j + k) / (1 + ‖z‖) ^ 7) := by
          dsimp [K_jk]
          rw [div_pow, div_pow, one_pow, pow_add]
          have h1z_ne : (1 + ‖z‖) ≠ 0 := by positivity
          have hc_ne : c ≠ 0 := hc.ne'
          field_simp [hc_ne, h1z_ne]
      _ ≤ K_jk * (1 / (1 + ‖z‖) ^ 2) := by
          have hpow : (1 + ‖z‖) ^ (j + k) * (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 7 := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
          refine mul_le_mul_of_nonneg_left ?_ hK_pos
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact hpow
      _ ≤ K_jk * (1 / (1 + y ^ 2)) := by
          gcongr
      _ = K_jk / (1 + y ^ 2) := mul_one_div _ _

/-- **Non-vacuous classical existence**: for arbitrary `0 < a`, `0 < c`, `0 < τ`, and any
`lam T : ℝ`, there exists an explicit classical solution `E₁` (constructed via Bromwich inversion
at abscissa `σ := |lam| + 3`) of
`IsHyperbolicDirichletLeftSol a c lam τ T (bromwichOrder7Waveform 0 (|lam| + 3)) E₁`,
with `bromwichOrder7Waveform 0 (|lam| + 3) (T / 2) > 0` whenever `T > 0`. -/
theorem exists_hyperbolic_dirichlet_left_sol {a c lam τ T : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hτ : 0 < τ) :
    ∃ E₁ : ℝ → ℝ → ℝ,
      IsHyperbolicDirichletLeftSol a c lam τ T (bromwichOrder7Waveform 0 (|lam| + 3)) E₁ ∧
      (0 < T → T / 2 ∈ Ioo 0 T ∧ 0 < E₁ 0 (T / 2)) := by
  let σ₀ : ℝ := |lam| + 2
  let σ : ℝ := |lam| + 3
  let disp : ℂ → ℂ := hyperbolicDispersion c lam τ
  let F : ℂ → ℝ → ℂ := fun z x ↦ intervalDirichletLeft a (disp z) (bromwichOrder7Hat 0 z) x
  let E₁ : ℝ → ℝ → ℝ := fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t
  have hσ₀σ : σ₀ < σ := by dsimp [σ₀, σ]; linarith
  have hparam : HasParamVerticalDecay σ Set.univ 2 F := hasParamVerticalDecay_wave ha hc hτ
  have h_decay : ∀ x ∈ Icc (-a) 0, HasHalfPlaneDecay σ₀ 2 (fun z ↦ F z x) :=
    fun x hx ↦ hasHalfPlaneDecay_intervalDirichletLeft_wave ha hc hτ x hx
  have h_cd2_swap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ E₁ p.2 p.1) := by
    rw [← contDiffOn_univ, ← univ_prod_univ]
    exact contDiffOn_bromwichHalfPlaneReal_param isOpen_univ hparam
  have h_cd2 : ContDiff ℝ 2 (Function.uncurry E₁) := by
    have hcomp : Function.uncurry E₁ = (fun p : ℝ × ℝ ↦ E₁ p.2 p.1) ∘ Prod.swap := rfl
    rw [hcomp]
    exact h_cd2_swap.comp (contDiff_snd.prodMk contDiff_fst)
  have h_pde : ∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ E₁ x t = 0 := by
    intro x hx t _
    have hx_Icc : x ∈ Icc (-a) 0 := Ioo_subset_Icc_self hx
    have hF_x : HasHalfPlaneDecay σ₀ 2 (fun z ↦ F z x) := h_decay x hx_Icc
    have ht2 : timeDeriv2 E₁ x t = bromwichHalfPlaneReal σ (fun z ↦ z ^ 2 * F z x) t := by
      simpa only [timeDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
        iteratedDeriv_bromwichHalfPlaneReal hF_x hσ₀σ (by norm_num : 2 ≤ 2) t
    have hx2 : spatialDeriv2 E₁ x t =
        bromwichHalfPlaneReal σ (fun z ↦ disp z ^ 2 * F z x) t := by
      have hcomm := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_univ hparam
        (by norm_num : 2 ≤ 2) (mem_univ x) (t := t)
      have hcongr' : (fun z : ℂ ↦ iteratedDeriv 2 (F z) x) = fun z : ℂ ↦ disp z ^ 2 * F z x := by
        ext z
        simp only [iteratedDeriv_succ, iteratedDeriv_zero, F]
        exact deriv_deriv_intervalDirichletLeft a (disp z) (bromwichOrder7Hat 0 z) x
      rw [hcongr'] at hcomm
      simpa only [spatialDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_zero] using hcomm
    have h_del : E₁ x (t - τ) =
        bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) t :=
      (bromwichHalfPlaneReal_sub_delay (hF_x.mono_order (Nat.zero_le 2)) hσ₀σ hτ.le t).symm
    have hF_t : HasHalfPlaneDecay σ₀ 0 (fun z ↦ z ^ 2 * F z x) := hF_x.pow_mul
    have hF_del : HasHalfPlaneDecay σ₀ 0 (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) :=
      (hF_x.mono_order (Nat.zero_le 2)).cexp_neg_mul hτ.le
    have hF_x2 : HasHalfPlaneDecay σ₀ 0 (fun z ↦ disp z ^ 2 * F z x) := by
      have hsub := ((hF_t.sub (hF_del.const_mul (lam : ℂ))).const_mul (((c : ℂ) ^ 2)⁻¹))
      have heq_open : Set.EqOn
          (fun z : ℂ ↦ ((c : ℂ) ^ 2)⁻¹ *
            (z ^ 2 * F z x - (lam : ℂ) * (Complex.exp (-z * (τ : ℂ)) * F z x)))
          (fun z : ℂ ↦ disp z ^ 2 * F z x) {z : ℂ | σ₀ < z.re} := by
        intro z hz
        have hz_ne : z ≠ 0 := fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Complex.zero_re] at hre
          have hz_gt := mem_ofPred_eq.mp hz
          dsimp [σ₀] at hz_gt
          linarith [abs_nonneg lam]
        have hsq := hyperbolicDispersion_sq hc.ne' lam τ hz_ne
        have hc2 : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne')
        have hcomm : -z * (τ : ℂ) = -(τ : ℂ) * z := by ring
        calc ((c : ℂ) ^ 2)⁻¹ *
              (z ^ 2 * F z x - (lam : ℂ) * (Complex.exp (-z * (τ : ℂ)) * F z x))
            = ((c : ℂ) ^ 2)⁻¹ *
                ((z ^ 2 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) * F z x) := by
                rw [hcomm]; ring
          _ = ((c : ℂ) ^ 2)⁻¹ * (((c : ℂ) ^ 2 * disp z ^ 2) * F z x) := by rw [hsq]
          _ = disp z ^ 2 * F z x := by
              rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc2, one_mul]
      refine ⟨hsub.1.congr heq_open.symm, fun σ₁ hσ₁ ↦ ?_⟩
      obtain ⟨C, hC, hb⟩ := hsub.2 σ₁ hσ₁
      refine ⟨C, hC, fun z hz ↦ ?_⟩
      have hmem_z : z ∈ {w : ℂ | σ₀ < w.re} := mem_ofPred_eq.mpr (hσ₁.trans_le hz)
      rw [← heq_open hmem_z]
      exact hb z hz
    have h_alg : ∀ y : ℝ,
        ((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2 * F ((σ : ℂ) + (y : ℂ) * Complex.I) x -
          (c : ℂ) ^ 2 * (disp ((σ : ℂ) + (y : ℂ) * Complex.I) ^ 2 *
            F ((σ : ℂ) + (y : ℂ) * Complex.I) x) -
          (lam : ℂ) * (Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
            F ((σ : ℂ) + (y : ℂ) * Complex.I) x) = 0 := by
      intro y
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hz : z ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp [z, σ] at hre
        linarith [abs_nonneg lam]
      have hsq := hyperbolicDispersion_sq hc.ne' lam τ hz
      have hcomm : -z * (τ : ℂ) = -(τ : ℂ) * z := by ring
      calc z ^ 2 * F z x - (c : ℂ) ^ 2 * (disp z ^ 2 * F z x) -
            (lam : ℂ) * (Complex.exp (-z * (τ : ℂ)) * F z x)
          = (z ^ 2 - (c : ℂ) ^ 2 * disp z ^ 2 -
              (lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) * F z x := by rw [hcomm]; ring
        _ = 0 := by rw [hsq]; ring
    rw [hyperbolicDelayOp_apply, ht2, hx2, h_del]
    have h_c2_mul : c ^ 2 * bromwichHalfPlaneReal σ (fun z ↦ disp z ^ 2 * F z x) t =
        bromwichHalfPlaneReal σ (fun z ↦ ((c ^ 2 : ℝ) : ℂ) * (disp z ^ 2 * F z x)) t :=
      (bromwichHalfPlaneReal_ofReal_mul σ (c ^ 2) _ t).symm
    have h_lam_mul : lam * bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) t =
        bromwichHalfPlaneReal σ (fun z ↦ (lam : ℂ) * (Complex.exp (-z * (τ : ℂ)) * F z x)) t :=
      (bromwichHalfPlaneReal_ofReal_mul σ lam _ t).symm
    rw [h_c2_mul, h_lam_mul,
      ← bromwichHalfPlaneReal_sub t hF_t (hF_x2.const_mul ((c ^ 2 : ℝ) : ℂ)) hσ₀σ,
      ← bromwichHalfPlaneReal_sub t (hF_t.sub (hF_x2.const_mul ((c ^ 2 : ℝ) : ℂ)))
        (hF_del.const_mul (lam : ℂ)) hσ₀σ]
    have h_zero : bromwichHalfPlane σ
        (fun z : ℂ ↦ z ^ 2 * F z x - ((c ^ 2 : ℝ) : ℂ) * (disp z ^ 2 * F z x) -
          (lam : ℂ) * (Complex.exp (-z * (τ : ℂ)) * F z x)) t =
        bromwichHalfPlane σ (fun _ ↦ 0) t := by
      refine bromwichHalfPlane_congr t fun y ↦ ?_
      push_cast
      exact h_alg y
    rw [bromwichHalfPlaneReal_def, h_zero, bromwichHalfPlane_zero, Complex.zero_re]
  have h_hist : ∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, E₁ x t = 0 := by
    intro x hx t ht
    exact bromwichHalfPlaneReal_eq_zero_of_nonpos ((h_decay x hx).mono_order (Nat.zero_le 2))
      hσ₀σ ht.2
  have h_vel : ∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0,
      derivWithin (fun s ↦ E₁ x s) (Ico (-τ) T) t = 0 := by
    intro x hx t ht
    rcases lt_trichotomy t T with htT | rfl | htT
    · have hF_x := h_decay x hx
      have h_cd1 : ContDiff ℝ 1 (fun s ↦ E₁ x s) :=
        (contDiff_bromwichHalfPlaneReal hF_x hσ₀σ).of_le (by norm_num)
      have h_deriv_eq : ∀ s : ℝ, deriv (fun r ↦ E₁ x r) s =
          bromwichHalfPlaneReal σ (fun z ↦ z * F z x) s := by
        intro s
        have h1 := iteratedDeriv_bromwichHalfPlaneReal hF_x hσ₀σ (by norm_num : 1 ≤ 2) s
        simpa only [iteratedDeriv_one, pow_one] using h1
      have h_deriv_zero : deriv (fun r ↦ E₁ x r) t = 0 := by
        rw [h_deriv_eq t]
        exact bromwichHalfPlaneReal_eq_zero_of_nonpos (hF_x.mul_id.mono_order (Nat.zero_le 1))
          hσ₀σ ht.2
      have h_diff_t : DifferentiableAt ℝ (fun r ↦ E₁ x r) t :=
        h_cd1.differentiable one_ne_zero t
      have ht_mem : t ∈ Ico (-τ) T := ⟨ht.1, htT⟩
      rw [h_diff_t.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (-τ) T t ht_mem)]
      exact h_deriv_zero
    · have h_eq : EqOn (fun s ↦ E₁ x s) 0 (Ico (-τ) t) := fun s hs ↦
        h_hist x hx s ⟨hs.1, hs.2.le.trans ht.2⟩
      rw [derivWithin_congr h_eq (h_hist x hx t ht)]
      simp
    · have hnot : ¬UniqueDiffWithinAt ℝ (Ico (-τ) T) t := by
        intro hu
        have hcl := hu.mem_closure
        have hsub : closure (Ico (-τ) T) ⊆ Iic T :=
          closure_minimal (fun _ h ↦ h.2.le) isClosed_Iic
        exact absurd (hsub hcl) (not_le.mpr htT)
      exact derivWithin_zero_of_not_uniqueDiffWithinAt hnot
  have h_outer : ∀ t ∈ Ioo 0 T, E₁ (-a) t = 0 := by
    intro t _
    have hF_zero : (fun z : ℂ ↦ F z (-a)) = fun _ ↦ 0 := by
      ext z; dsimp [F]; exact intervalDirichletLeft_eval_outer a (disp z) (bromwichOrder7Hat 0 z)
    dsimp [E₁]
    rw [hF_zero, bromwichHalfPlaneReal_zero]
  have h_iface : ∀ t ∈ Ioo 0 T, E₁ 0 t = bromwichOrder7Waveform 0 σ t := by
    intro t _
    have h_eq : ∀ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I) 0 =
        bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I) := by
      intro y
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hz_ge : |lam| + 2 ≤ z.re := by
        have hzre : z.re = σ := by simp [z]
        rw [hzre]; dsimp [σ]; linarith
      have hre := (hyperbolicDispersion_approx hc hτ hz_ge).2.2.2
      have hsinh : Complex.sinh (disp z * a) ≠ 0 := by
        refine Complex.sinh_ne_zero_of_re_pos ?_
        rw [Complex.re_mul_ofReal]
        exact mul_pos (lt_of_lt_of_le (by positivity) hre) ha
      exact intervalDirichletLeft_eval_interface (bromwichOrder7Hat 0 z) hsinh
    change bromwichHalfPlaneReal σ (fun z ↦ F z 0) t =
      bromwichHalfPlaneReal σ (bromwichOrder7Hat 0) t
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def, bromwichHalfPlane_congr t h_eq]
  refine ⟨E₁, (isHyperbolicDirichletLeftSol_iff a c lam τ T
      (bromwichOrder7Waveform 0 σ) E₁).mpr
    ⟨(h_cd2.of_le (by norm_num)).contDiffOn, h_cd2.contDiffOn, h_pde, h_hist, h_vel,
      h_outer, h_iface⟩, fun hT ↦ ?_⟩
  have hmid_mem : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < bromwichOrder7Waveform 0 σ (T / 2) :=
    bromwichOrder7Waveform_pos (by dsimp [σ]; linarith [abs_nonneg lam]) (by linarith)
  rw [h_iface (T / 2) hmid_mem]
  exact ⟨hmid_mem, hmid_pos⟩

/-- **Non-vacuity of `IsHyperbolicDNWRSeq`**: for all `0 < a`, `a = b`, `0 < c`, `0 < τ`, `0 < T`,
and arbitrary `lam θ : ℝ`, there exist explicit nontrivial classical sequences `(h, e₁, e₂)`
satisfying `IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂` with `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_hyperbolic_dnwr_seq {a b c lam τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂ ∧
      (T / 2 ∈ Ioo 0 T ∧ 0 < h 0 (T / 2)) := by
  subst hab
  obtain ⟨E₁, hE₁_sol, hE₁_mid⟩ := exists_hyperbolic_dirichlet_left_sol (a := a) (c := c)
    (lam := lam) (τ := τ) (T := T) ha hc hτ
  let h0 : ℝ → ℝ := bromwichOrder7Waveform 0 (|lam| + 3)
  let h : ℕ → ℝ → ℝ := fun k t ↦ (1 - 2 * θ) ^ k * h0 t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | k + 1 => (1 - 2 * θ) ^ k * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | k + 1 => -reflectOrigin (e₁ (k + 1)) x t
  refine ⟨h, e₁, e₂, (isHyperbolicDNWRSeq_iff a a c lam τ T θ h e₁ e₂).mpr fun k ↦ ?_, ?_⟩
  · have hk₁ : IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) := by
      simpa [h, e₁, h0] using isHyperbolicDirichletLeftSol_const_mul ((1 - 2 * θ) ^ k) hE₁_sol
    obtain ⟨hk₂, hk₂_trace⟩ := isHyperbolicNeumannRightSol_neg_reflectOrigin_of_dirichletLeft hk₁
    refine ⟨hk₁, hk₂, fun t ht ↦ ?_⟩
    change h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ -reflectOrigin (e₁ (k + 1)) 0 s) t
    rw [dnwrUpdate_of_neg θ (h k) (fun s ↦ -reflectOrigin (e₁ (k + 1)) 0 s) (hk₂_trace t ht)]
    simp [h, pow_succ']; ring
  · obtain ⟨hmid, hpos⟩ := hE₁_mid hT
    have hiface := ((isHyperbolicDirichletLeftSol_iff a c lam τ T h0 E₁).mp hE₁_sol).2.2.2.2.2.2
    have hh0 : h 0 (T / 2) = E₁ 0 (T / 2) := by simp [h, h0, hiface (T / 2) hmid]
    exact ⟨hmid, hh0.symm ▸ hpos⟩

/-- **Non-vacuity of `IsHyperbolicNNWRSeq`**: for all `0 < a`, `a = b`, `0 < c`, `0 < τ`, `0 < T`,
and arbitrary `lam θ : ℝ`, there exist explicit nontrivial classical sequences `(h, e₁, e₂, φ₁, φ₂)`
satisfying `IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂` with `0 < h 0 (T / 2)`. -/
theorem exists_nontrivial_hyperbolic_nnwr_seq {a b c lam τ T θ : ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂ ∧
      (T / 2 ∈ Ioo 0 T ∧ 0 < h 0 (T / 2)) := by
  subst hab
  obtain ⟨E₁, hE₁_sol, hE₁_mid⟩ := exists_hyperbolic_dirichlet_left_sol (a := a) (c := c)
    (lam := lam) (τ := τ) (T := T) ha hc hτ
  let h0 : ℝ → ℝ := bromwichOrder7Waveform 0 (|lam| + 3)
  let h : ℕ → ℝ → ℝ := fun k t ↦ (1 - 4 * θ) ^ k * h0 t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | k + 1 => (1 - 4 * θ) ^ k * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ match k with
    | 0 => 0
    | k + 1 => fun x t ↦ reflectOrigin (e₁ (k + 1)) x t
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | k + 1 => 2 * e₁ (k + 1) x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | k + 1 => 2 * reflectOrigin (e₁ (k + 1)) x t
  refine ⟨h, e₁, e₂, φ₁, φ₂,
    (isHyperbolicNNWRSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mpr fun k ↦ ?_, ?_⟩
  · have hk₁ : IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) := by
      simpa [h, e₁, h0] using isHyperbolicDirichletLeftSol_const_mul ((1 - 4 * θ) ^ k) hE₁_sol
    rcases (isHyperbolicDirichletLeftSol_iff a c lam τ T (h k) (e₁ (k + 1))).mp hk₁ with
      ⟨hk₁_c1, hk₁_c2, hk₁_pde, hk₁_hist, hk₁_vel, hk₁_out, hk₁_int⟩
    have hk₂ : IsHyperbolicDirichletRightSol a c lam τ T (h k) (e₂ (k + 1)) :=
      isHyperbolicDirichletRightSol_reflectOrigin hk₁
    have hflux_eq : ∀ t : ℝ,
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t =
        2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t := by
      intro t
      change boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (reflectOrigin (e₁ (k + 1))) (Icc 0 a) 0 t = _
      rw [boundarySpatialDeriv_Icc_right_reflectOrigin]; ring
    have hk_φ₁_base : IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ 2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) := by
      refine isHyperbolicNeumannLeftSol_const_mul 2 ?_
      exact (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
        ⟨hk₁_c1, hk₁_c2, hk₁_pde, hk₁_hist, hk₁_vel, hk₁_out, fun _ _ ↦ rfl⟩
    rcases (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mp hk_φ₁_base with
      ⟨hb1_c1, hb1_c2, hb1_pde, hb1_hist, hb1_vel, hb1_out, hb1_flux⟩
    have hk_φ₁ : IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t) (φ₁ (k + 1)) := by
      refine (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
        ⟨hb1_c1, hb1_c2, hb1_pde, hb1_hist, hb1_vel, hb1_out, fun t ht ↦ ?_⟩
      rw [hb1_flux t ht, hflux_eq t]
    have hk_φ₂_base : IsHyperbolicNeumannRightSol a c lam τ T
        (fun t ↦ -(2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)) (φ₂ (k + 1)) := by
      have hrefl := isHyperbolicNeumannRightSol_reflectOrigin
        ((isHyperbolicNeumannLeftSol_iff a c lam τ T
          (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₁ (k + 1))).mpr
          ⟨hk₁_c1, hk₁_c2, hk₁_pde, hk₁_hist, hk₁_vel, hk₁_out, fun _ _ ↦ rfl⟩)
      have h2 := isHyperbolicNeumannRightSol_const_mul 2 hrefl
      rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mp h2 with
        ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, h2_flux⟩
      refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
        ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, fun t ht ↦ ?_⟩
      rw [h2_flux t ht]; ring
    rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mp hk_φ₂_base with
      ⟨hb2_c1, hb2_c2, hb2_pde, hb2_hist, hb2_vel, hb2_out, hb2_flux⟩
    have hk_φ₂ : IsHyperbolicNeumannRightSol a c lam τ T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t)) (φ₂ (k + 1)) := by
      refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
        ⟨hb2_c1, hb2_c2, hb2_pde, hb2_hist, hb2_vel, hb2_out, fun t ht ↦ ?_⟩
      rw [hb2_flux t ht, hflux_eq t]
    refine ⟨hk₁, hk₂, hk_φ₁, hk_φ₂, fun t ht ↦ ?_⟩
    have h1_tr : φ₁ (k + 1) 0 t = 2 * h k t := by
      dsimp [φ₁]; rw [hk₁_int t ht]
    have h2_tr : φ₂ (k + 1) 0 t = 2 * h k t := by
      dsimp [φ₂]
      rw [reflectOrigin_apply, neg_zero, hk₁_int t ht]
    rw [nnwrUpdate_of_two_add_two θ (h k) (fun s ↦ φ₁ (k + 1) 0 s)
      (fun s ↦ φ₂ (k + 1) 0 s) h1_tr h2_tr]
    simp [h, pow_succ']; ring
  · obtain ⟨hmid, hpos⟩ := hE₁_mid hT
    have hiface := ((isHyperbolicDirichletLeftSol_iff a c lam τ T h0 E₁).mp hE₁_sol).2.2.2.2.2.2
    have hh0 : h 0 (T / 2) = E₁ 0 (T / 2) := by simp [h, h0, hiface (T / 2) hmid]
    exact ⟨hmid, hh0.symm ▸ hpos⟩

/-- Equal-subdomain hyperbolic DNWR benchmark instantiation (`a = b = 3`, `c = 1`, `lam = 1`,
`τ = 3`, `T = 6`): there exist nontrivial classical DNWR trajectories exhibiting two-iteration
convergence at `θ = 1 / 2` and linear convergence at `θ = 1 / 4`. -/
theorem hyperbolic_benchmark_dnwr :
    (∃ h e₁ e₂, IsHyperbolicDNWRSeq 3 3 1 1 3 6 (1 / 2) h e₁ e₂ ∧
      0 < h 0 3 ∧
      (∀ k ≥ 1, ∀ t ∈ Ioo (0 : ℝ) 6, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-3 : ℝ) 0, ∀ t ∈ Ico (-3 : ℝ) 6, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (0 : ℝ) 3, ∀ t ∈ Ico (-3 : ℝ) 6, e₂ k x t = 0)) ∧
    (∃ h e₁ e₂, IsHyperbolicDNWRSeq 3 3 1 1 3 6 (1 / 4) h e₁ e₂ ∧
      0 < h 0 3 ∧
      (∀ k : ℕ, h k 3 = (1 / 2 : ℝ) ^ k * h 0 3) ∧
      Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨h, e₁, e₂, hseq, hmid⟩ := exists_nontrivial_hyperbolic_dnwr_seq
      (a := 3) (b := 3) (c := 1) (lam := 1) (τ := 3) (T := 6) (θ := 1 / 2)
      (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
    have h2 := hyperbolic_dnwr_two_iter_convergence (by norm_num) rfl (by norm_num) hseq
    refine ⟨h, e₁, e₂, hseq, ?_, h2.1, h2.2.1, h2.2.2⟩
    simpa [show (6 : ℝ) / 2 = 3 by norm_num] using hmid.2
  · obtain ⟨h, e₁, e₂, hseq, hmid⟩ := exists_nontrivial_hyperbolic_dnwr_seq
      (a := 3) (b := 3) (c := 1) (lam := 1) (τ := 3) (T := 6) (θ := 1 / 4)
      (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
    have hlin := hyperbolic_dnwr_linear_convergence (by norm_num) rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hseq
    have heq := hyperbolic_dnwr_interface_eq (by norm_num) rfl (by norm_num) hseq
    refine ⟨h, e₁, e₂, hseq, ?_, fun k ↦ ?_, hlin.2.2.2 3 (by norm_num)⟩
    · simpa [show (6 : ℝ) / 2 = 3 by norm_num] using hmid.2
    · rw [heq k 3 (by norm_num), show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]

/-- Equal-subdomain hyperbolic NNWR benchmark instantiation (`a = b = 3`, `c = 1`, `lam = 1`,
`τ = 3`, `T = 6`): there exist nontrivial classical NNWR trajectories exhibiting two-iteration
convergence at `θ = 1 / 4` and linear convergence at `θ = 1 / 8`. -/
theorem hyperbolic_benchmark_nnwr :
    (∃ h e₁ e₂ φ₁ φ₂, IsHyperbolicNNWRSeq 3 3 1 1 3 6 (1 / 4) h e₁ e₂ φ₁ φ₂ ∧
      0 < h 0 3 ∧
      (∀ k ≥ 1, ∀ t ∈ Ioo (0 : ℝ) 6, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-3 : ℝ) 0, ∀ t ∈ Ico (-3 : ℝ) 6, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (0 : ℝ) 3, ∀ t ∈ Ico (-3 : ℝ) 6, e₂ k x t = 0)) ∧
    (∃ h e₁ e₂ φ₁ φ₂, IsHyperbolicNNWRSeq 3 3 1 1 3 6 (1 / 8) h e₁ e₂ φ₁ φ₂ ∧
      0 < h 0 3 ∧
      (∀ k : ℕ, h k 3 = (1 / 2 : ℝ) ^ k * h 0 3) ∧
      Tendsto (fun k ↦ h k 3) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, hmid⟩ := exists_nontrivial_hyperbolic_nnwr_seq
      (a := 3) (b := 3) (c := 1) (lam := 1) (τ := 3) (T := 6) (θ := 1 / 4)
      (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
    have h2 := hyperbolic_nnwr_two_iter_convergence (by norm_num) rfl (by norm_num) hseq
    refine ⟨h, e₁, e₂, φ₁, φ₂, hseq, ?_, h2.1, h2.2.1, h2.2.2.1⟩
    simpa [show (6 : ℝ) / 2 = 3 by norm_num] using hmid.2
  · obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, hmid⟩ := exists_nontrivial_hyperbolic_nnwr_seq
      (a := 3) (b := 3) (c := 1) (lam := 1) (τ := 3) (T := 6) (θ := 1 / 8)
      (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
    have hlin := hyperbolic_nnwr_linear_convergence (by norm_num) rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hseq
    have heq := hyperbolic_nnwr_interface_eq (by norm_num) rfl (by norm_num) hseq
    refine ⟨h, e₁, e₂, φ₁, φ₂, hseq, ?_, fun k ↦ ?_, hlin.2.2.2 3 (by norm_num)⟩
    · simpa [show (6 : ℝ) / 2 = 3 by norm_num] using hmid.2
    · rw [heq k 3 (by norm_num), show (1 - 4 * (1 / 8 : ℝ)) = 1 / 2 by norm_num]

/-! ### 4. Literal Printed NNWR Sign-Discrepancy Counterexample -/

/-- Stationarity under the unoriented hyperbolic NNWR boundary sign
`∂_x φ_2^k(0, t) = ∂_x e_1^k(0, t) - ∂_x e_2^k(0, t)` on `[0, b]`: for equal subdomains `a = b`,
reflection yields `φ_2^k(0, t) = -φ_1^k(0, t)` and the interface error remains stationary
(`h k t = h 0 t`) for all `k : ℕ`, `t ∈ (0, T)`, and any `θ : ℝ`. -/
theorem hyperbolic_nnwr_literal_stationary {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicNNWRLiteralSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = h 0 t := by
  subst hab
  have hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = h k t := by
    intro k t ht
    obtain ⟨_, _, hφ₁, hφ₂, hupd⟩ :=
      (isHyperbolicNNWRLiteralSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mp hseq k
    have h_neg_refl : IsHyperbolicNeumannRightSol a c lam τ T
        (fun s ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 s -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 s)
        (fun x s ↦ -reflectOrigin (φ₁ (k + 1)) x s) := by
      have hrefl := isHyperbolicNeumannRightSol_neg_reflectOrigin hφ₁
      rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mp hrefl with
        ⟨hr_c1, hr_c2, hr_pde, hr_hist, hr_vel, hr_out, hr_flux⟩
      refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
        ⟨hr_c1, hr_c2, hr_pde, hr_hist, hr_vel, hr_out, fun s hs ↦ hr_flux s hs⟩
    have huniq := hyperbolic_neumann_right_unique ha hτ hφ₂ h_neg_refl
      0 (left_mem_Icc.mpr ha.le) t ⟨by linarith [ht.1], ht.2⟩
    have hcancel : φ₂ (k + 1) 0 t = -φ₁ (k + 1) 0 t := by
      simpa [reflectOrigin_apply] using huniq
    rw [hupd t ht, nnwrUpdate_of_neg_cancel θ (h k)
      (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) hcancel]
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih => intro t ht; rw [hstep k t ht, ih t ht]

/-- Concrete non-convergent counterexample on the wave benchmark parameters (`a = b = 3, c = 1,
lam = 1, τ = 3, T = 6`): for every relaxation parameter `θ : ℝ` (including `θ ∈ (0, 1 / 2)` and
`θ = 1 / 4`), there exists a nontrivial classical trajectory of `IsHyperbolicNNWRLiteralSeq` with
`0 < h 0 3` whose interface error satisfies `h k 3 = h 0 3` for all `k` and does not converge to
`0`. -/
theorem hyperbolic_nnwr_literal_not_convergent (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsHyperbolicNNWRLiteralSeq 3 3 1 1 3 6 θ h e₁ e₂ φ₁ φ₂ ∧
      0 < h 0 3 ∧ (∀ k : ℕ, h k 3 = h 0 3) ∧
      ¬ Tendsto (fun k ↦ h k 3) atTop (𝓝 0) := by
  obtain ⟨E₁, hE₁_sol, hE₁_mid⟩ := exists_hyperbolic_dirichlet_left_sol
    (a := 3) (c := 1) (lam := 1) (τ := 3) (T := 6) (by norm_num) (by norm_num) (by norm_num)
  let h0 : ℝ → ℝ := bromwichOrder7Waveform 0 4
  let h : ℕ → ℝ → ℝ := fun _ t ↦ h0 t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | _ + 1 => E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ match k with
    | 0 => 0
    | _ + 1 => fun x t ↦ reflectOrigin E₁ x t
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | _ + 1 => 2 * E₁ x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun k x t ↦ match k with
    | 0 => 0
    | _ + 1 => -2 * reflectOrigin E₁ x t
  have hE₁_sol' : IsHyperbolicDirichletLeftSol 3 1 1 3 6 h0 E₁ := by
    have h4 : |(1 : ℝ)| + 3 = 4 := by norm_num
    simpa only [h4] using hE₁_sol
  rcases (isHyperbolicDirichletLeftSol_iff 3 1 1 3 6 h0 E₁).mp hE₁_sol' with
    ⟨hE₁_c1, hE₁_c2, hE₁_pde, hE₁_hist, hE₁_vel, hE₁_out, hE₁_int⟩
  have hseq : IsHyperbolicNNWRLiteralSeq 3 3 1 1 3 6 θ h e₁ e₂ φ₁ φ₂ := by
    rw [isHyperbolicNNWRLiteralSeq_iff]
    intro k
    have hk₁ : IsHyperbolicDirichletLeftSol 3 1 1 3 6 (h k) (e₁ (k + 1)) := hE₁_sol'
    have hk₂ : IsHyperbolicDirichletRightSol 3 1 1 3 6 (h k) (e₂ (k + 1)) :=
      isHyperbolicDirichletRightSol_reflectOrigin hk₁
    have hflux_eq : ∀ t : ℝ,
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-3) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 3) 0 t =
        2 * boundarySpatialDeriv E₁ (Icc (-3) 0) 0 t := by
      intro t
      change boundarySpatialDeriv E₁ (Icc (-3) 0) 0 t -
        boundarySpatialDeriv (reflectOrigin E₁) (Icc 0 3) 0 t = _
      rw [boundarySpatialDeriv_Icc_right_reflectOrigin]; ring
    have hk_φ₁_base : IsHyperbolicNeumannLeftSol 3 1 1 3 6
        (fun t ↦ 2 * boundarySpatialDeriv E₁ (Icc (-3) 0) 0 t) (φ₁ (k + 1)) := by
      refine isHyperbolicNeumannLeftSol_const_mul 2 ?_
      exact (isHyperbolicNeumannLeftSol_iff 3 1 1 3 6 _ _).mpr
        ⟨hE₁_c1, hE₁_c2, hE₁_pde, hE₁_hist, hE₁_vel, hE₁_out, fun _ _ ↦ rfl⟩
    rcases (isHyperbolicNeumannLeftSol_iff 3 1 1 3 6 _ _).mp hk_φ₁_base with
      ⟨hb_c1, hb_c2, hb_pde, hb_hist, hb_vel, hb_out, hb_flux⟩
    have hk_φ₁ : IsHyperbolicNeumannLeftSol 3 1 1 3 6
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-3) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 3) 0 t) (φ₁ (k + 1)) := by
      refine (isHyperbolicNeumannLeftSol_iff 3 1 1 3 6 _ _).mpr
        ⟨hb_c1, hb_c2, hb_pde, hb_hist, hb_vel, hb_out, fun t ht ↦ ?_⟩
      rw [hb_flux t ht, hflux_eq t]
    have hk_φ₂ : IsHyperbolicNeumannRightSol 3 1 1 3 6
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-3) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 3) 0 t) (φ₂ (k + 1)) := by
      have hrefl := isHyperbolicNeumannRightSol_neg_reflectOrigin hk_φ₁
      rcases (isHyperbolicNeumannRightSol_iff 3 1 1 3 6 _ _).mp hrefl with
        ⟨hr_c1, hr_c2, hr_pde, hr_hist, hr_vel, hr_out, hr_flux⟩
      refine (isHyperbolicNeumannRightSol_iff 3 1 1 3 6 _ _).mpr
        ⟨?_, ?_, ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
      · simpa [φ₂, φ₁, neg_mul] using hr_c1
      · simpa [φ₂, φ₁, neg_mul] using hr_c2
      · simpa [φ₂, φ₁, neg_mul] using hr_pde
      · simpa [φ₂, φ₁, neg_mul] using hr_hist
      · simpa [φ₂, φ₁, neg_mul] using hr_vel
      · simpa [φ₂, φ₁, neg_mul] using hr_out
      · simpa [φ₂, φ₁, neg_mul] using hr_flux t ht
    refine ⟨hk₁, hk₂, hk_φ₁, hk_φ₂, fun t ht ↦ ?_⟩
    have hcancel : φ₂ (k + 1) 0 t = -φ₁ (k + 1) 0 t := by
      simp [φ₁, φ₂, reflectOrigin_apply]
    rw [nnwrUpdate_of_neg_cancel θ (h k) (fun s ↦ φ₁ (k + 1) 0 s)
      (fun s ↦ φ₂ (k + 1) 0 s) hcancel]
  have hstat : ∀ k : ℕ, h k 3 = h 0 3 := fun k ↦
    hyperbolic_nnwr_literal_stationary (by norm_num) rfl (by norm_num) hseq k 3 (by norm_num)
  obtain ⟨hmid, hpos⟩ := hE₁_mid (by norm_num)
  have hh0_pos : 0 < h 0 3 := by
    have heq := hE₁_int 3 (by norm_num)
    simpa [h, h0, heq, show (6 : ℝ) / 2 = 3 by norm_num] using hpos
  refine ⟨h, e₁, e₂, φ₁, φ₂, hseq, hh0_pos, hstat, fun hlim ↦ ?_⟩
  have hconst_lim : Tendsto (fun _ : ℕ ↦ h 0 3) atTop (𝓝 (h 0 3)) := tendsto_const_nhds
  have hlim' : Tendsto (fun _ : ℕ ↦ h 0 3) atTop (𝓝 0) :=
    hlim.congr' (Eventually.of_forall fun k ↦ hstat k)
  have heq_0 : h 0 3 = 0 := tendsto_nhds_unique hconst_lim hlim'
  linarith

end Papers.arxiv_2408_11171


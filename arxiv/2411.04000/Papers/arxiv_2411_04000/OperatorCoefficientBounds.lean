module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2411_04000.Foundations
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.BanachHolomorphic.Analyticity
import PaperLib.Analysis.Complex.BoundarySchwarz.HigherOrder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# Operator Anderson–Rovnyak Bounds, the Domain Constant, and Background Theorems

Operator-valued Taylor coefficient inequalities, the domain constant `lambdaH`, and background
Bohr and Rogosinski theorems formalized under standard Lean axioms from Ahammed and Ahamed
(`arXiv:2411.04000v1`):

1. Operator Anderson–Rovnyak inequality at the origin (`a = 0`) and for general `a ∈ B(0, 1)`
   (with the factor `(1 + ‖a‖) ^ (n - 1)` and a counterexample to the unadjusted quotient), plus
   the normal-operator coefficient bound on `shiftedDisk γ`.
2. Domain constant `lambdaH`, its exact values on `B(0, 1)`, `shiftedDisk γ`, and `ℂ`, positivity
   on proper simply connected domains containing `B(0, 1)`, and an `ℓ²(ℕ)` counterexample when
   normality of `f 0` is omitted.
3. Classical and shifted-disk background results (Bohr, Rogosinski, operator Bohr on `shiftedDisk γ`
   with scalar initial term, and weighted `p`-Bohr on `shiftedDisk γ`), a `ℂ²` counterexample when
   `A₀ = a₀ I` is omitted, and analysis of the smooth derivative condition at the root `R`.

## Main declarations

* `Papers.arxiv_2411_04000.norm_maclaurinCoeff_le_sqrt_defect_mul_sqrt_defect`,
  `Papers.arxiv_2411_04000.norm_maclaurinCoeff_le_defect_of_isStarNormal`,
  `Papers.arxiv_2411_04000.norm_maclaurinCoeffAt_le_andersonRovnyak`,
  `Papers.arxiv_2411_04000.exists_counterexample_andersonRovnyak_printed`,
  `Papers.arxiv_2411_04000.norm_maclaurinCoeff_shiftedDisk_le_of_isStarNormal`.
* `Papers.arxiv_2411_04000.lambdaH`, `Papers.arxiv_2411_04000.lambdaH_ball_zero_one`,
  `Papers.arxiv_2411_04000.lambdaH_shiftedDisk`, `Papers.arxiv_2411_04000.lambdaH_pos`,
  `Papers.arxiv_2411_04000.unbounded_coeff_ratio_without_isStarNormal_l2`.
* `Papers.arxiv_2411_04000.theoremA_bohr`, `Papers.arxiv_2411_04000.theoremA_sharpness`,
  `Papers.arxiv_2411_04000.theoremB_rogosinski`, `Papers.arxiv_2411_04000.theoremB_sharpness`,
  `Papers.arxiv_2411_04000.theoremC_bohr_shiftedDisk`,
  `Papers.arxiv_2411_04000.theoremC_sharpness`,
  `Papers.arxiv_2411_04000.theoremD_generalized_bohr_shiftedDisk`,
  `Papers.arxiv_2411_04000.exists_counterexample_nonscalar_a0_finTwo`,
  `Papers.arxiv_2411_04000.eventually_strict_ineq_of_hasDerivAt_lt`,
  `Papers.arxiv_2411_04000.exists_smooth_root_strict_right_deriv_eq_zero`.

## Source correspondence

Corresponds to Sections 1–3 of Ahammed and Ahamed (`arXiv:2411.04000v1`), specifically Theorem A,
Theorem B, equation `\label{e-2.3}`, Theorem C, Lemma A, Lemma B, Theorem D, and equation
`\label{BS-eqq-2.3}`.

## Formalization Notes

* Equation `\label{e-2.3}`: the supremum defining `λ_H(Ω)` omits the hypothesis that the initial
  operator `A₀ = f(0)` is normal (`IsStarNormal (f 0)`), which is present in Lemma B; without
  normality of `f 0`, `unbounded_coeff_ratio_without_isStarNormal_l2`
  shows on `ℓ²(ℕ)` that `‖maclaurinCoeff f 1‖ / ‖1 - (f 0).modulus ^ 2‖` is unbounded on the unit
  ball of `H^∞(B(0, 1), B(ℓ²(ℕ)))`.
* Lemma A: the printed inequality omits the factor `(1 + |a|) ^ (n - 1)` in
  the numerator when `n ≥ 2` and `a ≠ 0`; `exists_counterexample_andersonRovnyak_printed` gives an
  explicit counterexample at `n = 2`, `a = 1 / 2`, while
  `norm_maclaurinCoeffAt_le_andersonRovnyak` establishes the sharp bound with `(1 + ‖a‖) ^ (n - 1)`.
* Theorems C and D (`\label{BS-thm-3.11}` and `\label{BS-eqq-2.3}`): the printed statement of
  Theorem C omits the scalar-initial condition `A₀ = a₀ I` (stated in Theorem D and used in the
  proofs), and `exists_counterexample_nonscalar_a0_finTwo` shows that without `A₀ = a₀ I` the Bohr
  radius `(1 + γ) / (3 + γ)` fails on `ℂ²`. At the end of Theorem D, the strict derivative
  inequality `\label{BS-eqq-2.3}` at the root `R` is a sufficient condition for
  `(1 + γ) φ₀(t) < (2 / p) ∑_{n=1}^∞ φ_n(t)` on `(R, R + ε)`
  (`eventually_strict_ineq_of_hasDerivAt_lt`), rather than an equivalence:
  `exists_smooth_root_strict_right_deriv_eq_zero` constructs a smooth weight sequence in `ℱ` for
  which the strict inequality holds on `(1 / 2, 1)` while both sides of `\label{BS-eqq-2.3}` vanish
  at `t = 1 / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2411_04000

open Filter Metric Set Topology
open scoped ComplexConjugate InnerProduct InnerProductSpace Real

/-! ### Section 5: Operator Anderson–Rovnyak Inequality and Shifted-Disk Bound -/

section AndersonRovnyak

private lemma integral_circleMap_pow_zero {ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * π), circleMap 0 ρ θ ^ n = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℂ := fun θ ↦ (ρ : ℂ) ^ n * ((n : ℂ) * Complex.I)⁻¹ *
    Complex.exp ((n : ℂ) * θ * Complex.I)
  have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt F (circleMap 0 ρ θ ^ n) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I
    refine (((Complex.hasDerivAt_exp _).comp θ h1).const_mul
      ((ρ : ℂ) ^ n * ((n : ℂ) * Complex.I)⁻¹)).congr_deriv ?_
    rw [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
    field_simp [hn0, Complex.I_ne_zero]
  have h2pi : Complex.exp ((n : ℂ) * (2 * π : ℝ) * Complex.I) = 1 := by
    rw [show (n : ℂ) * (2 * π : ℝ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_circleMap 0 ρ).pow n).intervalIntegrable 0 (2 * π))]
  dsimp [F]; rw [h2pi]; simp

private lemma integral_conj_circleMap_pow_mul_holo {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 ρ θ ^ m) * g (circleMap 0 ρ θ) =
      (2 * π : ℂ) * (ρ : ℂ) ^ (2 * m) * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
  have hci :=
    (hg.mono (closedBall_subset_ball hρ1)).circleIntegral_one_div_sub_center_pow_smul hρ0 m
  have hmul := congrArg (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) * z) hci
  have hlhs : (ρ : ℂ) ^ (2 * m) * ∮ z in C(0, ρ), (1 / (z - 0) ^ (m + 1)) • g z =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ (circleMap 0 ρ θ ^ m) * g (circleMap 0 ρ θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set z : ℂ := circleMap 0 ρ θ
    have hzz : z * starRingEnd ℂ z = (ρ : ℂ) ^ 2 := by
      rw [Complex.mul_conj', norm_circleMap_zero, abs_of_pos hρ0]
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul,
      show (ρ : ℂ) ^ (2 * m) = z ^ m * (starRingEnd ℂ z) ^ m by rw [pow_mul, ← hzz, mul_pow]]
    calc (z ^ m * (starRingEnd ℂ z) ^ m) * ((z * Complex.I) * (1 / z ^ (m + 1) * g z))
        = (z ^ (m + 1) / z ^ (m + 1)) * (Complex.I * (starRingEnd ℂ (z ^ m) * g z)) := by
            rw [map_pow, pow_succ]; ring
      _ = Complex.I * (starRingEnd ℂ (z ^ m) * g z) := by
            rw [div_self (pow_ne_zero (m + 1) (circleMap_ne_center hρ0.ne')), one_mul]
  have hrhs : (ρ : ℂ) ^ (2 * m) *
      ((2 * π * Complex.I / (m.factorial : ℂ)) • iteratedDeriv m g 0) =
      Complex.I * ((2 * π : ℂ) * (ρ : ℂ) ^ (2 * m) *
        (iteratedDeriv m g 0 / (m.factorial : ℂ))) := by rw [smul_eq_mul]; ring
  rw [hlhs, hrhs] at hmul
  exact mul_left_cancel₀ Complex.I_ne_zero hmul

private lemma sq_sub_norm_apply_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (u : H) :
    ‖u‖ ^ 2 - ‖T u‖ ^ 2 ≤ ‖(1 : H →L[ℂ] H) - T† ∘L T‖ * ‖u‖ ^ 2 := by
  let D : H →L[ℂ] H := (1 : H →L[ℂ] H) - T† ∘L T
  have heq : ‖u‖ ^ 2 - ‖T u‖ ^ 2 = RCLike.re ⟪u, D u⟫_ℂ := by
    dsimp only [D]
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, map_sub, inner_self_eq_norm_sq,
      inner_self_eq_norm_sq]
  rw [heq]
  exact (RCLike.re_le_norm _).trans <| (norm_inner_le_norm u (D u)).trans <| by
    rw [sq, mul_left_comm]; exact mul_le_mul_of_nonneg_left (D.le_opNorm u) (norm_nonneg u)

/-- **Operator Anderson–Rovnyak inequality at the origin**: for a holomorphic contraction `B` on
`B(0, 1)` and `n ≥ 1`, `‖maclaurinCoeff B n‖ ≤ ‖1 - (B 0)† ∘L B 0‖^(1/2) ‖1 - B 0 ∘L (B 0)†‖^(1/2)`.
-/
theorem norm_maclaurinCoeff_le_sqrt_defect_mul_sqrt_defect {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : ℂ → H →L[ℂ] H}
    (hB : IsUnitBallHolomorphicOn (ball 0 1) B) {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeff B n‖ ≤
      ‖(1 : H →L[ℂ] H) - (B 0)† ∘L B 0‖ ^ (1 / 2 : ℝ) *
        ‖(1 : H →L[ℂ] H) - B 0 ∘L (B 0)†‖ ^ (1 / 2 : ℝ) := by
  let D₁ : H →L[ℂ] H := (1 : H →L[ℂ] H) - (B 0)† ∘L B 0
  let D₂ : H →L[ℂ] H := (1 : H →L[ℂ] H) - B 0 ∘L (B 0)†
  have hmain : ∀ u v : H, 2 * RCLike.re ⟪v, maclaurinCoeff B n u⟫_ℂ ≤
      ‖D₁‖ * ‖u‖ ^ 2 + ‖D₂‖ * ‖v‖ ^ 2 := by
    intro u v
    let x : H := ((B 0)†) v
    let Φ : ℂ → H := fun z ↦ B z (u + z ^ n • x)
    have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) := fun z hz ↦
      ((hB.1.differentiableAt (isOpen_ball.mem_nhds hz)).clm_apply
        ((differentiableAt_const u).add ((differentiableAt_id.pow n).smul_const x))
        ).differentiableWithinAt
    let w₀ : H := B 0 u; let wₙ : H := maclaurinCoeff B n u + B 0 x
    have hcoeff_0 : Φ 0 = w₀ := by simp [Φ, w₀, show n ≠ 0 by omega]
    have hcoeff_n : maclaurinCoeff Φ n = wₙ := by
      have hx_diff : DifferentiableOn ℂ (fun z ↦ B z x) (ball 0 1) :=
        (ContinuousLinearMap.apply ℂ H x).differentiable.comp_differentiableOn hB.1
      have hcd1 : ContDiffAt ℂ n (fun z ↦ B z u) 0 :=
        (((ContinuousLinearMap.apply ℂ H u).differentiable.comp_differentiableOn
          hB.1).contDiffOn_of_completeSpace isOpen_ball |>.contDiffAt
          (ball_mem_nhds 0 one_pos)).of_le (le_top : (n : WithTop ℕ∞) ≤ ⊤)
      have hcd2 : ContDiffAt ℂ n (fun z ↦ z ^ n • B z x) 0 :=
        (((differentiable_id.pow n).differentiableOn.smul
          hx_diff).contDiffOn_of_completeSpace isOpen_ball |>.contDiffAt
          (ball_mem_nhds 0 one_pos)).of_le (le_top : (n : WithTop ℕ∞) ≤ ⊤)
      rw [show Φ = fun z ↦ B z u + z ^ n • B z x from funext fun z ↦ by simp [Φ, map_add, map_smul],
        maclaurinCoeff_def, iteratedDeriv_fun_add hcd1 hcd2, smul_add, ← maclaurinCoeff_def,
        ← maclaurinCoeff_def, show maclaurinCoeff (fun z ↦ B z u) n = maclaurinCoeff B n u from by
          simpa [Function.comp_def] using
            (map_maclaurinCoeff (ContinuousLinearMap.apply ℂ H u) hB.1 n).symm,
        maclaurinCoeff_pow_smul hx_diff n n]
      simp [wₙ]
    have hρ_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2 ≤ ‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2 := by
      rintro ρ ⟨hρ0, hρ1⟩
      let γ : ℝ → ℂ := circleMap 0 ρ
      have hΦ_cont : Continuous fun θ : ℝ ↦ Φ (γ θ) :=
        (hΦ_diff.continuousOn.mono (sphere_subset_ball hρ1)).comp_continuous
          (continuous_circleMap 0 ρ) fun θ ↦ circleMap_mem_sphere 0 hρ0.le θ
      let P : ℂ → H := fun z ↦ w₀ + z ^ n • wₙ
      have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (γ θ) - P (γ θ)‖ ^ 2 :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
      have hint_mode : ∀ (y : H) (m : ℕ),
          ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪(γ θ) ^ m • y, Φ (γ θ)⟫_ℂ =
            2 * π * (ρ ^ (2 * m) * RCLike.re ⟪y, maclaurinCoeff Φ m⟫_ℂ) := fun y m ↦ by
        let g : ℂ → ℂ := fun z ↦ ⟪y, Φ z⟫_ℂ
        have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
          (innerSL ℂ y).differentiable.comp_differentiableOn hΦ_diff
        have hci := integral_conj_circleMap_pow_mul_holo hg_diff hρ0 hρ1 m
        have hg_coeff : iteratedDeriv m g 0 / (m.factorial : ℂ) = ⟪y, maclaurinCoeff Φ m⟫_ℂ := by
          have hmp := (map_maclaurinCoeff (innerSL ℂ y) hΦ_diff m).symm
          rwa [maclaurinCoeff_def, smul_eq_mul, inv_mul_eq_div] at hmp
        rw [hg_coeff] at hci
        have hre := congrArg Complex.re hci
        have hcont_c : Continuous fun θ : ℝ ↦ starRingEnd ℂ (γ θ ^ m) * g (γ θ) :=
          (continuous_star.comp ((continuous_circleMap 0 ρ).pow m)).mul
            ((innerSL ℂ y).continuous.comp hΦ_cont)
        have hre_int : (∫ θ in (0 : ℝ)..(2 * π), starRingEnd ℂ (γ θ ^ m) * g (γ θ)).re =
            ∫ θ in (0 : ℝ)..(2 * π), (starRingEnd ℂ (γ θ ^ m) * g (γ θ)).re := by
          simpa [Complex.reCLM_apply] using
            (Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable 0 (2 * π))).symm
        have hre_lhs : (∫ θ in (0 : ℝ)..(2 * π), (starRingEnd ℂ (γ θ ^ m) * g (γ θ)).re) =
            ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪(γ θ) ^ m • y, Φ (γ θ)⟫_ℂ :=
          intervalIntegral.integral_congr fun θ _ ↦ by simp [g, inner_smul_left]
        rw [← hre_lhs, ← hre_int, hre, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]; rfl
      have hint_w₀ : ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪w₀, Φ (γ θ)⟫_ℂ = 2 * π * ‖w₀‖ ^ 2 := by
        simpa [hcoeff_0, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hint_mode w₀ 0
      have hint_wₙ : ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪(γ θ) ^ n • wₙ, Φ (γ θ)⟫_ℂ =
          2 * π * (ρ ^ (2 * n) * ‖wₙ‖ ^ 2) := by
        simpa [hcoeff_n, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hint_mode wₙ n
      have hint_zero : ∀ a b : H,
          ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪a, (γ θ) ^ n • b⟫_ℂ = 0 := fun a b ↦ by
        have hi : IntervalIntegrable (fun θ : ℝ ↦ γ θ ^ n * ⟪a, b⟫_ℂ)
            MeasureTheory.volume 0 (2 * π) :=
          (((continuous_circleMap 0 ρ).pow n).mul continuous_const).intervalIntegrable 0 (2 * π)
        have hre_int : (∫ θ in (0 : ℝ)..(2 * π), γ θ ^ n * ⟪a, b⟫_ℂ).re =
            ∫ θ in (0 : ℝ)..(2 * π), (γ θ ^ n * ⟪a, b⟫_ℂ).re := by
          simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm
        have hre_lhs : (∫ θ in (0 : ℝ)..(2 * π), (γ θ ^ n * ⟪a, b⟫_ℂ).re) =
            ∫ θ in (0 : ℝ)..(2 * π), RCLike.re ⟪a, (γ θ) ^ n • b⟫_ℂ :=
          intervalIntegral.integral_congr fun θ _ ↦ by simp [inner_smul_right]
        rw [← hre_lhs, ← hre_int, intervalIntegral.integral_mul_const,
          integral_circleMap_pow_zero hn, zero_mul, Complex.zero_re]
      have hΦ_bound : ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (γ θ)‖ ^ 2 ≤
          2 * π * (‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2) := by
        have hint_ux : ∫ θ in (0 : ℝ)..(2 * π), ‖u + (γ θ) ^ n • x‖ ^ 2 =
            2 * π * (‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2) := by
          have hexp : ∀ θ : ℝ, ‖u + (γ θ) ^ n • x‖ ^ 2 =
              (‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2) + 2 * RCLike.re ⟪u, (γ θ) ^ n • x⟫_ℂ := fun θ ↦ by
            rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_pow, norm_circleMap_zero, abs_of_pos hρ0,
              mul_pow, ← pow_mul, mul_comm n 2]; ring
          have hi_re : IntervalIntegrable (fun θ : ℝ ↦ 2 * RCLike.re ⟪u, (γ θ) ^ n • x⟫_ℂ)
              MeasureTheory.volume 0 (2 * π) :=
            (continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner
              (((continuous_circleMap 0 ρ).pow n).smul continuous_const)))).intervalIntegrable _ _
          rw [intervalIntegral.integral_congr fun θ _ ↦ hexp θ,
            intervalIntegral.integral_add intervalIntegrable_const hi_re,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul, hint_zero u x, mul_zero, add_zero]
        exact (intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((hΦ_cont.norm.pow 2).intervalIntegrable _ _)
          (((continuous_const.add (((continuous_circleMap 0 ρ).pow n).smul
            continuous_const)).norm.pow 2).intervalIntegrable _ _)
          fun θ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (((B (γ θ)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hB.2 (γ θ) (by
              rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1)))) 2
          ).trans_eq hint_ux
      have hsub_exp : ∀ θ : ℝ, ‖Φ (γ θ) - P (γ θ)‖ ^ 2 =
          ‖Φ (γ θ)‖ ^ 2 + (‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2) -
            2 * RCLike.re ⟪w₀, Φ (γ θ)⟫_ℂ - 2 * RCLike.re ⟪(γ θ) ^ n • wₙ, Φ (γ θ)⟫_ℂ +
            2 * RCLike.re ⟪w₀, (γ θ) ^ n • wₙ⟫_ℂ := fun θ ↦ by
        have hP_sq : ‖P (γ θ)‖ ^ 2 = ‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2 +
            2 * RCLike.re ⟪w₀, (γ θ) ^ n • wₙ⟫_ℂ := by
          dsimp only [P]
          rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_pow, norm_circleMap_zero,
            abs_of_pos hρ0, mul_pow, ← pow_mul, show n * 2 = 2 * n by omega]; ring
        have hcross : RCLike.re ⟪Φ (γ θ), P (γ θ)⟫_ℂ =
            RCLike.re ⟪w₀, Φ (γ θ)⟫_ℂ + RCLike.re ⟪(γ θ) ^ n • wₙ, Φ (γ θ)⟫_ℂ := by
          rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm]
          dsimp only [P]; rw [inner_add_left, Complex.add_re]; rfl
        rw [norm_sub_sq (𝕜 := ℂ), hP_sq, hcross]; ring
      have hexp_int : ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (γ θ) - P (γ θ)‖ ^ 2 =
          (∫ θ in (0 : ℝ)..(2 * π), ‖Φ (γ θ)‖ ^ 2) -
            2 * π * (‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2) := by
        simp_rw [hsub_exp]
        have hi1 : IntervalIntegrable (fun θ ↦ ‖Φ (γ θ)‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
          (hΦ_cont.norm.pow 2).intervalIntegrable 0 (2 * π)
        have hi3 : IntervalIntegrable (fun θ ↦ 2 * RCLike.re ⟪w₀, Φ (γ θ)⟫_ℂ)
            MeasureTheory.volume 0 (2 * π) :=
          (continuous_const.mul (Complex.continuous_re.comp
            ((innerSL ℂ w₀).continuous.comp hΦ_cont))).intervalIntegrable 0 (2 * π)
        have hi4 : IntervalIntegrable (fun θ ↦ 2 * RCLike.re ⟪(γ θ) ^ n • wₙ, Φ (γ θ)⟫_ℂ)
            MeasureTheory.volume 0 (2 * π) :=
          (continuous_const.mul (Complex.continuous_re.comp
            (((continuous_circleMap 0 ρ).pow n |>.smul continuous_const).inner hΦ_cont))
            ).intervalIntegrable 0 (2 * π)
        have hi5 : IntervalIntegrable (fun θ ↦ 2 * RCLike.re ⟪w₀, (γ θ) ^ n • wₙ⟫_ℂ)
            MeasureTheory.volume 0 (2 * π) :=
          (continuous_const.mul (Complex.continuous_re.comp
            (continuous_const.inner ((continuous_circleMap 0 ρ).pow n |>.smul continuous_const)))
            ).intervalIntegrable 0 (2 * π)
        rw [intervalIntegral.integral_add ((hi1.add intervalIntegrable_const |>.sub hi3).sub hi4)
          hi5, intervalIntegral.integral_sub (hi1.add intervalIntegrable_const |>.sub hi3) hi4,
          intervalIntegral.integral_sub (hi1.add intervalIntegrable_const) hi3,
          intervalIntegral.integral_add hi1 intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hint_w₀, hint_wₙ, hint_zero w₀ wₙ]; ring
      exact le_of_mul_le_mul_left (by linarith) Real.two_pi_pos
    have htend : Tendsto (fun ρ : ℝ ↦ ‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2 -
        (‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2)) (𝓝[<] (1 : ℝ))
        (𝓝 (‖w₀‖ ^ 2 + ‖wₙ‖ ^ 2 - (‖u‖ ^ 2 + ‖x‖ ^ 2))) := by
      have hcont : Continuous fun ρ : ℝ ↦
          ‖w₀‖ ^ 2 + ρ ^ (2 * n) * ‖wₙ‖ ^ 2 - (‖u‖ ^ 2 + ρ ^ (2 * n) * ‖x‖ ^ 2) := by fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : ‖w₀‖ ^ 2 + ‖wₙ‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖x‖ ^ 2 := by
      have := le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun ρ hρ ↦ sub_nonpos.mpr (hρ_le ρ hρ))
      linarith
    have hcs : 2 * RCLike.re ⟪v, wₙ⟫_ℂ - ‖v‖ ^ 2 ≤ ‖wₙ‖ ^ 2 := by
      have h0 : 0 ≤ ‖wₙ - v‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at h0
      change 0 ≤ ‖wₙ‖ ^ 2 - 2 * RCLike.re ⟪v, wₙ⟫_ℂ + ‖v‖ ^ 2 at h0; linarith
    have hinner_wn : RCLike.re ⟪v, wₙ⟫_ℂ = RCLike.re ⟪v, maclaurinCoeff B n u⟫_ℂ + ‖x‖ ^ 2 := by
      dsimp only [wₙ, x]
      rw [inner_add_right,
        ← ContinuousLinearMap.adjoint_inner_left (B 0) (ContinuousLinearMap.adjoint (B 0) v) v,
        map_add, inner_self_eq_norm_sq]
    have hD₁ : ‖u‖ ^ 2 - ‖w₀‖ ^ 2 ≤ ‖D₁‖ * ‖u‖ ^ 2 := sq_sub_norm_apply_sq_le (B 0) u
    have hD₂ : ‖v‖ ^ 2 - ‖x‖ ^ 2 ≤ ‖D₂‖ * ‖v‖ ^ 2 := by
      simpa [D₂, x] using sq_sub_norm_apply_sq_le ((B 0)†) v
    linarith
  rw [← Real.sqrt_eq_rpow ‖D₁‖, ← Real.sqrt_eq_rpow ‖D₂‖]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun u ↦ ?_
  have hsq : ‖maclaurinCoeff B n u‖ ^ 2 ≤ ‖D₁‖ * ‖D₂‖ * ‖u‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg D₂) with h20 | h2pos
    · have ht : ∀ t : ℝ, 0 < t → 2 * ‖maclaurinCoeff B n u‖ ^ 2 ≤ t * (‖D₁‖ * ‖u‖ ^ 2) := by
        intro t ht
        have hm := hmain ((t : ℂ) • u) (maclaurinCoeff B n u)
        have hre : RCLike.re ⟪maclaurinCoeff B n u, (t : ℂ) • maclaurinCoeff B n u⟫_ℂ =
            t * ‖maclaurinCoeff B n u‖ ^ 2 := by
          rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
        rw [map_smul, hre, norm_smul, Complex.norm_of_nonneg ht.le, mul_pow, ← h20, zero_mul,
          add_zero] at hm
        exact le_of_mul_le_mul_left (by linarith : t * (2 * ‖maclaurinCoeff B n u‖ ^ 2) ≤
          t * (t * (‖D₁‖ * ‖u‖ ^ 2))) ht
      have htend0 : Tendsto (fun t : ℝ ↦ t * (‖D₁‖ * ‖u‖ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous fun t : ℝ ↦ t * (‖D₁‖ * ‖u‖ ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim : 2 * ‖maclaurinCoeff B n u‖ ^ 2 ≤ 0 :=
        ge_of_tendsto htend0 (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t h ↦ ht t h.1)
      have hzero : ‖maclaurinCoeff B n u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖maclaurinCoeff B n u‖]
      rw [hzero, ← h20, mul_zero, zero_mul]
    · have hm := hmain u (((‖D₂‖⁻¹ : ℝ) : ℂ) • maclaurinCoeff B n u)
      have hre : RCLike.re ⟪((‖D₂‖⁻¹ : ℝ) : ℂ) • maclaurinCoeff B n u,
          maclaurinCoeff B n u⟫_ℂ = ‖D₂‖⁻¹ * ‖maclaurinCoeff B n u‖ ^ 2 := by
        rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
          RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
      rw [hre, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr h2pos.le), mul_pow, inv_pow,
        show ‖D₂‖ * ((‖D₂‖ ^ 2)⁻¹ * ‖maclaurinCoeff B n u‖ ^ 2) =
          ‖D₂‖⁻¹ * ‖maclaurinCoeff B n u‖ ^ 2 by field_simp [h2pos.ne']] at hm
      have hinv_le : ‖D₂‖⁻¹ * ‖maclaurinCoeff B n u‖ ^ 2 ≤ ‖D₁‖ * ‖u‖ ^ 2 := by linarith
      exact ((inv_mul_le_iff₀ h2pos).mp hinv_le).trans_eq (by ring)
  rw [← Real.sqrt_mul (norm_nonneg D₁), ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (mul_nonneg (norm_nonneg D₁) (norm_nonneg D₂))]
  exact hsq

private lemma defect_sqrt_eq_norm_modulus_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) [IsStarNormal T] :
    ‖(1 : H →L[ℂ] H) - T† ∘L T‖ ^ (1 / 2 : ℝ) * ‖(1 : H →L[ℂ] H) - T ∘L T†‖ ^ (1 / 2 : ℝ) =
      ‖(1 : H →L[ℂ] H) - T.modulus ^ 2‖ := by
  have hmod : T.modulus ^ 2 = T† ∘L T := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus]
  have hcomm : T ∘L T† = T† ∘L T := by
    have := (inferInstance : IsStarNormal T).star_comm_self
    simpa [Commute, SemiconjBy, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.star_eq_adjoint] using this.symm
  rw [hcomm, ← hmod, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)]

/-- **Normal-operator origin Anderson–Rovnyak bound**: when `B 0` is normal,
`‖maclaurinCoeff B n‖ ≤ ‖1 - (B 0).modulus ^ 2‖` for every `n ≥ 1`. -/
theorem norm_maclaurinCoeff_le_defect_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : ℂ → H →L[ℂ] H}
    (hB : IsUnitBallHolomorphicOn (ball 0 1) B) [IsStarNormal (B 0)] {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeff B n‖ ≤ ‖(1 : H →L[ℂ] H) - (B 0).modulus ^ 2‖ :=
  (norm_maclaurinCoeff_le_sqrt_defect_mul_sqrt_defect hB hn).trans_eq
    (defect_sqrt_eq_norm_modulus_sq (B 0))

private lemma iteratedDeriv_one_sub_mul_inv_pow' (β : ℂ) (m r : ℕ) {u : ℂ}
    (hu : 1 - β * u ≠ 0) :
    iteratedDeriv m (fun w : ℂ ↦ ((1 - β * w)⁻¹) ^ (r + 1)) u =
      (Nat.ascFactorial (r + 1) m : ℂ) * β ^ m * ((1 - β * u)⁻¹) ^ (r + 1 + m) := by
  induction m generalizing r u with
  | zero => simp
  | succ m ih =>
    have hopen : IsOpen {w : ℂ | 1 - β * w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv m (fun w : ℂ ↦ ((1 - β * w)⁻¹) ^ (r + 1)) =ᶠ[𝓝 u]
        fun w : ℂ ↦ ((Nat.ascFactorial (r + 1) m : ℂ) * β ^ m) *
          ((1 - β * w)⁻¹) ^ (r + 1 + m) :=
      eventually_of_mem (hopen.mem_nhds hu) fun w hw ↦ ih r hw
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - β * w) (-β) u := by
      simpa using ((hasDerivAt_id u).const_mul β).const_sub 1
    have hpow := ((hlin.fun_inv hu).fun_pow (r + 1 + m)).const_mul
      ((Nat.ascFactorial (r + 1) m : ℂ) * β ^ m)
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv, Nat.ascFactorial_succ, Nat.cast_mul,
      Nat.cast_add, pow_succ, show r + 1 + m - 1 = r + m by omega]
    have heq_inv : -(-β) / (1 - β * u) ^ 2 = β * ((1 - β * u)⁻¹) ^ 2 := by field_simp [hu]
    calc (Nat.ascFactorial (r + 1) m : ℂ) * β ^ m *
          ((↑(r + 1) + ↑m) * ((1 - β * u)⁻¹) ^ (r + m) * (- -β / (1 - β * u) ^ 2))
        = (↑(r + 1) + ↑m) * (Nat.ascFactorial (r + 1) m : ℂ) * (β ^ m * β) *
            (((1 - β * u)⁻¹) ^ (r + m) * ((1 - β * u)⁻¹) ^ 2) := by rw [heq_inv]; ring
      _ = (↑(r + 1) + ↑m) * (Nat.ascFactorial (r + 1) m : ℂ) * β ^ (m + 1) *
            ((1 - β * u)⁻¹) ^ (r + 1 + (m + 1)) := by
            rw [← pow_succ, ← pow_add, show r + m + 2 = r + 1 + (m + 1) by omega]

private lemma iteratedDeriv_pow_zero_complex (m j : ℕ) :
    iteratedDeriv j (fun w : ℂ ↦ w ^ m) 0 = if j = m then (m.factorial : ℂ) else 0 := by
  have h1 : maclaurinCoeff (fun w : ℂ ↦ w ^ m) j = if j = m then 1 else 0 := by
    refine maclaurinCoeff_eq_of_hasSum_ball (f := fun w : ℂ ↦ w ^ m)
      (c := fun k : ℕ ↦ if k = m then 1 else 0) (fun z _ ↦ ?_) j
    exact (by simpa using hasSum_ite_eq m (z ^ m) :
      HasSum (fun k : ℕ ↦ if k = m then z ^ m else 0) (z ^ m)).congr_fun
      fun k ↦ by split_ifs with h <;> simp [h]
  rw [maclaurinCoeff_def, smul_eq_mul] at h1
  have h2 := congrArg ((j.factorial : ℂ) * ·) h1
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul] at h2
  rw [h2]; split_ifs with h <;> simp [h]

private lemma scalar_maclaurinCoeffAt_eq_moebius_sum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let ψ : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
    maclaurinCoeffAt f a k =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ k *
        ∑ m ∈ Finset.Icc 1 k, maclaurinCoeff (f ∘ ψ) m *
          (((k - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (k - m) := by
  intro ψ
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hnega_lt : ‖-a‖ < 1 := by simpa using ha_lt
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - a) / (1 - starRingEnd ℂ a * ζ)
  have hψ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt
  have hψ_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt
  have hφ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hφ_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hinv : ∀ ζ ∈ ball (0 : ℂ) 1, ψ (φ ζ) = ζ := fun ζ hζ ↦
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hζ
  let g : ℂ → ℂ := f ∘ ψ
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hf.comp hψ_diff hψ_maps
  let b : ℕ → ℂ := maclaurinCoeff g
  let P : ℂ → ℂ := fun w ↦ ∑ m ∈ Finset.range (k + 1), b m * w ^ m
  let r : ℂ → ℂ := fun w ↦ g w - P w
  have hP_diff : DifferentiableOn ℂ P (ball 0 1) :=
    (Differentiable.fun_sum fun m _ ↦
      (differentiable_const _).mul (differentiable_pow m)).differentiableOn
  have hr_diff : DifferentiableOn ℂ r (ball 0 1) := hg_diff.sub hP_diff
  have hvan_r : ∀ j < k + 1, Complex.taylorCoeffZero r j = 0 := fun j hj ↦ by
    have hg_cd := ((hg_diff.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)).of_le
      (le_top : (j : WithTop ℕ∞) ≤ ⊤)
    have hP_cd := ((hP_diff.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)).of_le
      (le_top : (j : WithTop ℕ∞) ≤ ⊤)
    have hPj : iteratedDeriv j P 0 = (j.factorial : ℂ) * b j := by
      rw [show P = fun w ↦ ∑ m ∈ Finset.range (k + 1), b m * w ^ m from rfl,
        iteratedDeriv_fun_sum (fun m _ ↦ by fun_prop),
        Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) fun m _ hm ↦ by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero_complex,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm.symm), mul_zero],
        iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero_complex,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
    have hgj : iteratedDeriv j g 0 = (j.factorial : ℂ) * b j := by
      dsimp only [b]; rw [maclaurinCoeff_def, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    rw [Complex.taylorCoeffZero_def, show r = g - P from rfl, iteratedDeriv_sub hg_cd hP_cd, hPj,
      hgj, sub_self, zero_div]
  obtain ⟨hr_fac, _⟩ :=
    PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero (k + 1) hr_diff hvan_r
  have hq_diff := PaperLib.Complex.differentiableOn_originQuotient (k + 1) hr_diff
  let q : ℂ → ℂ := PaperLib.Complex.originQuotient (k + 1) r
  let hfun : ℕ → ℂ → ℂ := fun m ζ ↦ b m * ((1 - starRingEnd ℂ a * ζ)⁻¹) ^ m
  let G : ℕ → ℂ → ℂ := fun m ζ ↦ (ζ - a) ^ m • hfun m ζ
  let S₁ : ℂ → ℂ := fun _ ↦ b 0
  let S₂ : ℂ → ℂ := fun ζ ↦ ∑ m ∈ Finset.Icc 1 k, G m ζ
  let H₀ : ℂ → ℂ := fun ζ ↦ (ζ - a) * ((1 - starRingEnd ℂ a * ζ)⁻¹) ^ (k + 1) * q (φ ζ)
  let S₃ : ℂ → ℂ := fun ζ ↦ (ζ - a) ^ k • H₀ ζ
  have hsplit_eq : EqOn f (fun ζ ↦ S₁ ζ + S₂ ζ + S₃ ζ) (ball 0 1) := fun ζ hζ ↦ by
    have hrange : P (φ ζ) = S₁ ζ + S₂ ζ := by
      have hset : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      dsimp only [P, S₁, S₂]; rw [hset, Finset.sum_insert (by simp), pow_zero, mul_one]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [G, hfun, φ]; rw [div_pow, div_eq_mul_inv, inv_pow, smul_eq_mul]; ring
    have hrem : r (φ ζ) = S₃ ζ := by
      rw [hr_fac (φ ζ)]; dsimp only [S₃, H₀, φ]
      rw [div_pow, div_eq_mul_inv, inv_pow, smul_eq_mul, pow_succ', pow_succ']; ring
    rw [show f ζ = g (φ ζ) from by dsimp [g]; rw [hinv ζ hζ],
      show g (φ ζ) = P (φ ζ) + r (φ ζ) from by dsimp [r]; ring, hrange, hrem]
  have hden_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 - starRingEnd ℂ a * ζ)⁻¹) (ball 0 1) :=
    fun ζ hζ ↦ ((differentiableWithinAt_const 1).sub ((differentiableWithinAt_const _).mul
      differentiableWithinAt_id)).inv (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ ha)
  have hhfun_cd : ∀ m : ℕ, ContDiffAt ℂ k (hfun m) a := fun m ↦
    (((hden_diff.pow m).const_mul (b m)).contDiffOn isOpen_ball |>.contDiffAt
      (isOpen_ball.mem_nhds ha)).of_le (le_top : (k : WithTop ℕ∞) ≤ ⊤)
  have hG_cd : ∀ m : ℕ, ContDiffAt ℂ k (G m) a := fun m ↦
    ((by fun_prop : ContDiffAt ℂ k (fun ζ : ℂ ↦ (ζ - a) ^ m) a)).smul (hhfun_cd m)
  have hH₀_cd : ContDiffAt ℂ k H₀ a :=
    ((((differentiableOn_id.sub (differentiableOn_const a)).mul (hden_diff.pow (k + 1))).mul
      (hq_diff.comp hφ_diff hφ_maps)).contDiffOn isOpen_ball |>.contDiffAt
      (isOpen_ball.mem_nhds ha)).of_le (le_top : (k : WithTop ℕ∞) ≤ ⊤)
  have hderiv_f : iteratedDeriv k f a = ∑ m ∈ Finset.Icc 1 k, iteratedDeriv k (G m) a := by
    have hev : f =ᶠ[𝓝 a] fun ζ ↦ S₁ ζ + S₂ ζ + S₃ ζ :=
      eventually_of_mem (isOpen_ball.mem_nhds ha) hsplit_eq
    have h1 : iteratedDeriv k S₁ a = 0 := by
      dsimp only [S₁]; rw [iteratedDeriv_const]; simp [show k ≠ 0 by omega]
    have h3 : iteratedDeriv k S₃ a = 0 := by
      dsimp only [S₃]; rw [TauCeti.iteratedDeriv_pow_sub_smul_self hH₀_cd]; simp [H₀]
    have hadd12 : iteratedDeriv k (fun ζ ↦ (S₁ ζ + S₂ ζ) + S₃ ζ) a =
        iteratedDeriv k (fun ζ ↦ S₁ ζ + S₂ ζ) a + iteratedDeriv k S₃ a :=
      iteratedDeriv_fun_add (contDiffAt_const.add (ContDiffAt.sum fun m _ ↦ hG_cd m))
        (((by fun_prop : ContDiffAt ℂ k (fun ζ : ℂ ↦ (ζ - a) ^ k) a)).smul hH₀_cd)
    have hadd1 : iteratedDeriv k (fun ζ ↦ S₁ ζ + S₂ ζ) a =
        iteratedDeriv k S₁ a + iteratedDeriv k S₂ a :=
      iteratedDeriv_fun_add contDiffAt_const (ContDiffAt.sum fun m _ ↦ hG_cd m)
    rw [hev.iteratedDeriv_eq k, hadd12, hadd1, h1, h3, zero_add, add_zero]
    exact iteratedDeriv_fun_sum fun m _ ↦ hG_cd m
  have haa : 1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hterm : ∀ m ∈ Finset.Icc 1 k, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (G m) a =
      b m * (((k - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (k - m) *
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ k := fun m hm ↦ by
    have hm1 := (Finset.mem_Icc.mp hm).1; have hmk := (Finset.mem_Icc.mp hm).2
    let r_idx := m - 1; let d := k - m
    have hmd : m + d = k := by omega
    have hleib := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul m d
      ((hhfun_cd m).of_le (Nat.cast_le.mpr hmd.le))
    rw [hmd] at hleib
    change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (G m) a = _
    rw [smul_eq_mul, smul_eq_mul] at hleib; rw [hleib]
    have hinv_d : iteratedDeriv d (hfun m) a =
        b m * (((Nat.ascFactorial (r_idx + 1) d : ℕ) : ℂ) * (starRingEnd ℂ a) ^ d *
          ((1 - starRingEnd ℂ a * a)⁻¹) ^ k) := by
      dsimp only [hfun]
      rw [iteratedDeriv_const_mul_field (b m), ← Nat.sub_add_cancel hm1,
        iteratedDeriv_one_sub_mul_inv_pow' (starRingEnd ℂ a) d r_idx
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha),
        show r_idx + 1 + d = k by dsimp [r_idx, d]; omega]
    rw [hinv_d, haa, Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add, Nat.cast_mul,
      show r_idx + d = k - 1 by dsimp [r_idx, d]; omega]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]; ring
  rw [maclaurinCoeffAt_def, smul_eq_mul, hderiv_f, Finset.mul_sum, Finset.sum_congr rfl hterm,
    ← Finset.sum_mul, mul_comm]

/-- **Sharp operator Anderson–Rovnyak inequality** for Taylor coefficients at `a ∈ B(0, 1)` and
`n ≥ 1`, carrying the factor `(1 + ‖a‖) ^ (n - 1) / (1 - ‖a‖ ^ 2) ^ n`. -/
theorem norm_maclaurinCoeffAt_le_andersonRovnyak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : ℂ → H →L[ℂ] H}
    (hB : IsUnitBallHolomorphicOn (ball 0 1) B) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeffAt B a n‖ ≤
      ‖(1 : H →L[ℂ] H) - (B a)† ∘L B a‖ ^ (1 / 2 : ℝ) *
        ‖(1 : H →L[ℂ] H) - B a ∘L (B a)†‖ ^ (1 / 2 : ℝ) *
        (1 + ‖a‖) ^ (n - 1) / (1 - ‖a‖ ^ 2) ^ n := by
  have h1a2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
  by_cases hzero : maclaurinCoeffAt B a n = 0
  · rw [hzero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (pow_nonneg (by positivity) _)) (pow_nonneg h1a2.le _)
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector ℂ (maclaurinCoeffAt B a n)
    (norm_ne_zero_iff.mpr hzero)
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hnega_lt : ‖-a‖ < 1 := by simpa using ha_lt
  let ψ : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
  let C : ℂ → H →L[ℂ] H := B ∘ ψ
  have hC : IsUnitBallHolomorphicOn (ball 0 1) C := hB.comp_mapsTo
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt)
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt)
  let K : ℝ := ‖(1 : H →L[ℂ] H) - (B a)† ∘L B a‖ ^ (1 / 2 : ℝ) *
    ‖(1 : H →L[ℂ] H) - B a ∘L (B a)†‖ ^ (1 / 2 : ℝ)
  have hb_le : ∀ {m : ℕ}, 1 ≤ m → ‖maclaurinCoeff C m‖ ≤ K := fun hm ↦ by
    simpa [K, C, ψ] using norm_maclaurinCoeff_le_sqrt_defect_mul_sqrt_defect hC hm
  let f : ℂ → ℂ := ℓ ∘ B
  have hsum := scalar_maclaurinCoeffAt_eq_moebius_sum
    (ℓ.differentiable.comp_differentiableOn hB.1) ha hn
  dsimp only at hsum
  have hnorm_lhs : ‖maclaurinCoeffAt B a n‖ = ‖maclaurinCoeffAt f a n‖ := by
    rw [← map_maclaurinCoeffAt ℓ isOpen_ball hB.1 ha n, hℓ_eq]; simp [Complex.norm_real]
  rw [hnorm_lhs, hsum, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg h1a2.le, inv_pow,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg h1a2.le _)
  have htri : ‖∑ m ∈ Finset.Icc 1 n, maclaurinCoeff (f ∘ ψ) m *
      (((n - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (n - m)‖ ≤
      ∑ m ∈ Finset.Icc 1 n, ‖maclaurinCoeff (f ∘ ψ) m‖ *
        ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m) :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_natCast]
  have hsum_bin : ∑ m ∈ Finset.Icc 1 n, ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m) =
      (1 + ‖a‖) ^ (n - 1) := by
    rw [Finset.sum_bij (s := Finset.Icc 1 n) (t := Finset.range n)
      (f := fun m ↦ ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m))
      (g := fun j ↦ ((n - 1).choose j : ℝ) * ‖a‖ ^ ((n - 1) - j)) (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by simp⟩)
      (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; congr 2; omega)]
    have hap := (add_pow (1 : ℝ) ‖a‖ (n - 1)).symm
    rw [show (n - 1) + 1 = n by omega] at hap; simpa [one_pow, mul_comm] using hap
  refine htri.trans <|
    (Finset.sum_le_sum fun m hm ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hsum_bin])
  have hm_le : ‖maclaurinCoeff (f ∘ ψ) m‖ ≤ K := by
    rw [show f ∘ ψ = ℓ ∘ C from rfl, ← map_maclaurinCoeff ℓ hC.1 m]
    exact (ℓ.le_opNorm _).trans <| by rw [hℓ_norm, one_mul]; exact hb_le (Finset.mem_Icc.mp hm).1
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm_le (by positivity)

/-- Explicit holomorphic contraction `B` on `B(0, 1)` at `a = 1 / 2` and `n = 2` showing that the
factor `(1 + ‖a‖) ^ (n - 1)` cannot be omitted from the Anderson–Rovnyak bound. -/
theorem exists_counterexample_andersonRovnyak_printed :
    ∃ (B : ℂ → ℂ →L[ℂ] ℂ) (a : ℂ) (n : ℕ),
      a ∈ ball (0 : ℂ) 1 ∧ 1 ≤ n ∧ IsUnitBallHolomorphicOn (ball 0 1) B ∧
      ‖(1 : ℂ →L[ℂ] ℂ) - (B a)† ∘L B a‖ ^ (1 / 2 : ℝ) *
        ‖(1 : ℂ →L[ℂ] ℂ) - B a ∘L (B a)†‖ ^ (1 / 2 : ℝ) / (1 - ‖a‖ ^ 2) ^ n <
      ‖maclaurinCoeffAt B a n‖ := by
  let a : ℂ := (1 / 2 : ℝ)
  have ha : a ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [a]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let φ : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  let g : ℂ → ℂ := fun w ↦ w * Complex.diskMoebiusAdd (1 / 4 : ℝ) w
  let B : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ g (φ z) • (1 : ℂ →L[ℂ] ℂ)
  have hsc_m : Complex.IsDiskSchur (Complex.diskMoebiusAdd (1 / 4 : ℝ)) :=
    Complex.isDiskSchur_diskMoebiusAdd (by norm_num)
  have hg_schur : Complex.IsDiskSchur g := Complex.isDiskSchur_id.mul hsc_m
  have hφ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hφ_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hB : IsUnitBallHolomorphicOn (ball 0 1) B :=
    ⟨(hg_schur.differentiableOn.comp hφ_diff hφ_maps).smul_const _, fun z hz ↦ by
      dsimp [B]; rw [norm_smul, show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
        ContinuousLinearMap.norm_id, mul_one]; exact hg_schur.norm_le_one (hφ_maps hz)⟩
  have hrhs_eq : ‖(1 : ℂ →L[ℂ] ℂ) - (B a)† ∘L B a‖ ^ (1 / 2 : ℝ) *
      ‖(1 : ℂ →L[ℂ] ℂ) - B a ∘L (B a)†‖ ^ (1 / 2 : ℝ) / (1 - ‖a‖ ^ 2) ^ 2 = 16 / 9 := by
    rw [show B a = 0 by simp [B, φ, g]]; norm_num [a]
  let ψ : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
  let f : ℂ → ℂ := fun z ↦ g (φ z)
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := hg_schur.differentiableOn.comp hφ_diff hφ_maps
  have hB_at : maclaurinCoeffAt B a 2 = maclaurinCoeffAt f a 2 • (1 : ℂ →L[ℂ] ℂ) := by
    rw [show B = fun z ↦ f z • (1 : ℂ →L[ℂ] ℂ) from rfl, maclaurinCoeffAt_def, maclaurinCoeffAt_def]
    have hcd := ((hf_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds ha)).of_le
      (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
    rw [iteratedDeriv_smul_const hcd (1 : ℂ →L[ℂ] ℂ), smul_assoc]
  have hfψ_eq : EqOn (f ∘ ψ) g (ball 0 1) := fun w hw ↦ by
    have hφψ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa using ha_lt : ‖-a‖ < 1) hw
    change g (φ (ψ w)) = g w; rw [show φ (ψ w) = w by simpa [φ, ψ, neg_neg] using hφψ]
  have hg1 : maclaurinCoeff g 1 = (1 / 4 : ℝ) := by
    simpa [g, pow_one, smul_eq_mul, Complex.diskMoebiusAdd_apply] using
      maclaurinCoeff_pow_smul hsc_m.differentiableOn 1 1
  have hg2 : maclaurinCoeff g 2 = (15 / 16 : ℝ) := by
    rw [show maclaurinCoeff g 2 = maclaurinCoeff (Complex.diskMoebiusAdd (1 / 4 : ℝ)) 1 by
        simpa [g, pow_one, smul_eq_mul] using maclaurinCoeff_pow_smul hsc_m.differentiableOn 1 2,
      maclaurinCoeff_eq_taylorCoeffZero,
      Complex.taylorCoeffZero_diskMoebiusAdd_succ (a := (1 / 4 : ℝ)) (by norm_num) (by decide)]
    norm_num
  have hsum := scalar_maclaurinCoeffAt_eq_moebius_sum hf_diff ha (by decide : 1 ≤ 2)
  dsimp only at hsum
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    maclaurinCoeff_congr hfψ_eq 1, maclaurinCoeff_congr hfψ_eq 2, hg1, hg2] at hsum
  refine ⟨B, a, 2, ha, by decide, hB, ?_⟩
  have hmac_f : maclaurinCoeffAt f a 2 = ((17 / 9 : ℝ) : ℂ) := by
    rw [hsum, show starRingEnd ℂ a = (1 / 2 : ℂ) by dsimp [a]; rw [Complex.conj_ofReal]; norm_num,
      show ‖a‖ ^ 2 = (1 / 4 : ℝ) by dsimp [a]; rw [Complex.norm_real]; norm_num]; norm_num
  rw [hrhs_eq, hB_at, hmac_f, norm_smul,
    show (1 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.id ℂ ℂ from rfl,
    ContinuousLinearMap.norm_id, mul_one, Complex.norm_of_nonneg (by norm_num)]; norm_num

/-- **Normal-operator coefficient bound on `shiftedDisk γ`**: for `0 ≤ γ < 1`, a holomorphic
contraction `f` on `shiftedDisk γ` with `f 0` normal, and `n ≥ 1`,
`‖maclaurinCoeff f n‖ ≤ ‖1 - (f 0).modulus ^ 2‖ / (1 + γ)`. -/
theorem norm_maclaurinCoeff_shiftedDisk_le_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    [IsStarNormal (f 0)] {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeff f n‖ ≤ ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ / (1 + γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let τ : ℂ → ℂ := fun w ↦ (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)
  have hτ_diff : DifferentiableOn ℂ τ (ball 0 1) :=
    ((differentiableOn_id.sub (differentiableOn_const _)).div_const _).mono (subset_univ _)
  have hτ_maps : MapsTo τ (ball 0 1) (shiftedDisk γ) := fun w hw ↦ by
    rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ1]
    have hne : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
    rwa [show ((1 - γ : ℝ) : ℂ) * τ w + (γ : ℂ) = w by dsimp [τ]; rw [mul_div_cancel₀ _ hne]; ring,
      ← mem_ball_zero_iff]
  let B : ℂ → H →L[ℂ] H := f ∘ τ
  have hB : IsUnitBallHolomorphicOn (ball 0 1) B := hf.comp_mapsTo hτ_diff hτ_maps
  have hBγ : B (γ : ℂ) = f 0 := by simp [B, τ]
  have hγ_mem : (γ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hγ0]; exact hγ1
  have har := norm_maclaurinCoeffAt_le_andersonRovnyak hB hγ_mem hn
  rw [hBγ, defect_sqrt_eq_norm_modulus_sq (f 0), Complex.norm_of_nonneg hγ0] at har
  have hcoeff : maclaurinCoeff f n = ((1 - γ : ℝ) : ℂ) ^ n • maclaurinCoeffAt B (γ : ℂ) n := by
    have hne_c : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
    have hf_eq : EqOn f (fun z ↦ B (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))) (ball 0 1) := fun z _ ↦ by
      dsimp [B, τ]; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hne_c]
    rw [maclaurinCoeff_congr hf_eq n]
    refine maclaurinCoeff_eq_of_hasSum_ball (f := fun z ↦ B (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)))
      (c := fun k ↦ ((1 - γ : ℝ) : ℂ) ^ k • maclaurinCoeffAt B (γ : ℂ) k) (fun z hz ↦ ?_) n
    have hmem : ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) ∈ ball (γ : ℂ) (1 - γ) := by
      rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg h1γ.le]
      exact mul_lt_of_lt_one_right h1γ (mem_ball_zero_iff.mp hz)
    have hsub_ball : ball (γ : ℂ) (1 - γ) ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_iff_norm] at hw; rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - (γ : ℂ)) + (γ : ℂ)‖ := by ring_nf
        _ ≤ ‖w - (γ : ℂ)‖ + ‖(γ : ℂ)‖ := norm_add_le _ _
        _ < (1 - γ) + γ := by rw [Complex.norm_of_nonneg hγ0]; linarith
        _ = 1 := by ring
    refine (Complex.hasSum_taylorSeries_on_ball (f := B) (c := (γ : ℂ)) (r := 1 - γ)
      (hB.1.mono hsub_ball) hmem).congr_fun fun k ↦ ?_
    rw [add_sub_cancel_right, mul_pow, maclaurinCoeffAt_def, smul_comm, smul_smul, smul_smul,
      smul_smul]
    congr 1; ring
  rw [hcoeff, norm_smul, norm_pow, Complex.norm_of_nonneg h1γ.le]
  refine (mul_le_mul_of_nonneg_left har (pow_nonneg h1γ.le n)).trans_eq ?_
  rw [show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring, mul_pow, show n = (n - 1) + 1 by omega,
    pow_succ (1 + γ) (n - 1)]
  field_simp [h1γ.ne', (by linarith : 1 + γ ≠ 0)]
  rw [show (n - 1) + 1 = n by omega]

end AndersonRovnyak

/-! ### Section 6: The Domain Constant `lambdaH` -/

section LambdaH

private lemma norm_smul_one_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (c : ℂ) : ‖c • (1 : H →L[ℂ] H)‖ = ‖c‖ := by
  rw [norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.norm_id, mul_one]

private lemma isStarNormal_and_defect_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) :
    IsStarNormal (c • (1 : H →L[ℂ] H)) ∧
      (1 : H →L[ℂ] H) - (c • (1 : H →L[ℂ] H)).modulus ^ 2 =
        ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hadj : (c • (1 : H →L[ℂ] H))† = starRingEnd ℂ c • (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, one_apply_eq_self, inner_smul_left,
        smul_apply, one_apply_eq_self, inner_smul_right]
  refine ⟨⟨ContinuousLinearMap.ext fun x ↦ ?_⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint, hadj]
    simp [smul_smul, mul_comm]
  · rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hadj, sub_apply,
      ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self,
      smul_smul, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul]; rfl

/-- The operator Bohr-coefficient domain constant `λ_H(Ω)`. -/
noncomputable def lambdaH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (f : ℂ → H →L[ℂ] H) (n : ℕ), 1 ≤ n ∧
    IsUnitBallHolomorphicOn Ω f ∧ IsStarNormal (f 0) ∧
    (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 ∧
    r = ‖maclaurinCoeff f n‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ }

theorem lambdaH_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) :
    lambdaH H Ω = sSup { r : ℝ | ∃ (f : ℂ → H →L[ℂ] H) (n : ℕ), 1 ≤ n ∧
      IsUnitBallHolomorphicOn Ω f ∧ IsStarNormal (f 0) ∧
      (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 ∧
      r = ‖maclaurinCoeff f n‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ } := rfl

private lemma bddAbove_lambdaH_set (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω) :
    BddAbove { r : ℝ | ∃ (f : ℂ → H →L[ℂ] H) (n : ℕ), 1 ≤ n ∧
      IsUnitBallHolomorphicOn Ω f ∧ IsStarNormal (f 0) ∧
      (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 ∧
      r = ‖maclaurinCoeff f n‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ } :=
  ⟨1, fun _ ⟨_, _, hm, hg, _, hg_ne, hr⟩ ↦ hr ▸ (div_le_one (norm_pos_iff.mpr hg_ne)).mpr
    (norm_maclaurinCoeff_le_defect_of_isStarNormal (hg.mono hball) hm)⟩

/-- Non-negativity `0 ≤ lambdaH H Ω` for every domain `Ω`. -/
theorem lambdaH_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) : 0 ≤ lambdaH H Ω :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Upper bound `lambdaH H Ω ≤ 1` whenever `B(0, 1) ⊆ Ω`. -/
theorem lambdaH_le_one_of_ball_subset (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω) : lambdaH H Ω ≤ 1 := by
  refine Real.sSup_le (fun r ⟨f, n, hn, hf, _, hne, hr⟩ ↦ ?_) zero_le_one
  rw [hr]
  exact (div_le_one (norm_pos_iff.mpr hne)).mpr
    (norm_maclaurinCoeff_le_defect_of_isStarNormal (hf.mono hball) hn)

/-- Domain monotonicity `lambdaH H Ω₂ ≤ lambdaH H Ω₁` for `B(0, 1) ⊆ Ω₁ ⊆ Ω₂`. -/
theorem lambdaH_antitone (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω₁ Ω₂ : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    lambdaH H Ω₂ ≤ lambdaH H Ω₁ := by
  by_cases hemp : { r : ℝ | ∃ (f : ℂ → H →L[ℂ] H) (n : ℕ), 1 ≤ n ∧
      IsUnitBallHolomorphicOn Ω₂ f ∧ IsStarNormal (f 0) ∧
      (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 ∧
      r = ‖maclaurinCoeff f n‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ } = ∅
  · rw [lambdaH_def, hemp, Real.sSup_empty]; exact lambdaH_nonneg H Ω₁
  rw [lambdaH_def, lambdaH_def]
  exact csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun r ⟨f, n, hn, hf, hnorm, hne0, hr⟩ ↦
    le_csSup (bddAbove_lambdaH_set H hball) ⟨f, n, hn, hf.mono hsub, hnorm, hne0, hr⟩

/-- Coefficient bound `‖maclaurinCoeff f n‖ ≤ lambdaH H Ω * ‖1 - (f 0).modulus ^ 2‖` for normal
`f 0` and `n ≥ 1`. -/
theorem norm_maclaurinCoeff_le_lambdaH_mul_defect {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f) [IsStarNormal (f 0)]
    {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeff f n‖ ≤ lambdaH H Ω * ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ := by
  by_cases hzero : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 = 0
  · have hle := norm_maclaurinCoeff_le_defect_of_isStarNormal (hf.mono hball) hn
    rw [hzero, norm_zero] at hle ⊢; linarith [norm_nonneg (maclaurinCoeff f n)]
  rw [lambdaH_def]
  exact (div_le_iff₀ (norm_pos_iff.mpr hzero)).mp <|
    le_csSup (bddAbove_lambdaH_set H hball) ⟨f, n, hn, hf, inferInstance, hzero, rfl⟩

/-- Scalar-initial coefficient bound `‖maclaurinCoeff f n‖ ≤ lambdaH H Ω * (1 - ‖a₀‖ ^ 2)` when
`maclaurinCoeff f 0 = a₀ • 1` and `n ≥ 1`. -/
theorem norm_maclaurinCoeff_le_lambdaH_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ} (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeff f n‖ ≤ lambdaH H Ω * (1 - ‖a₀‖ ^ 2) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [Subsingleton.elim (maclaurinCoeff f n) 0, norm_zero]
    have hl0 : lambdaH H Ω = 0 := le_antisymm
      (Real.sSup_le (fun _ ⟨_, _, _, _, _, hne, _⟩ ↦ absurd (Subsingleton.elim _ _) hne) le_rfl)
      (lambdaH_nonneg H Ω)
    rw [hl0, zero_mul]
  · have hf0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
    obtain ⟨hsn, hdefect⟩ := isStarNormal_and_defect_smul_one (H := H) a₀
    have hsn' : IsStarNormal (f 0) := hf0 ▸ hsn
    have ha0_le : ‖a₀‖ ≤ 1 := by
      have h1 := hf.2 0 (hball (mem_ball_self zero_lt_one))
      rwa [hf0, norm_smul_one_clm] at h1
    have hnorm_def : ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ = 1 - ‖a₀‖ ^ 2 := by
      rw [hf0, hdefect, norm_smul_one_clm, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith [norm_nonneg a₀])]
    simpa [hnorm_def] using norm_maclaurinCoeff_le_lambdaH_mul_defect hball hf hn

/-- Exact value `lambdaH H (B(0, 1)) = 1` on any nontrivial Hilbert space `H`. -/
theorem lambdaH_ball_zero_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] : lambdaH H (ball (0 : ℂ) 1) = 1 := by
  refine le_antisymm (lambdaH_le_one_of_ball_subset H Subset.rfl) ?_
  let f : ℂ → H →L[ℂ] H := fun z ↦ z • (1 : H →L[ℂ] H)
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f :=
    ⟨differentiableOn_id.smul_const _, fun z hz ↦ by
      rw [norm_smul_one_clm]; exact (mem_ball_zero_iff.mp hz).le⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hsn : IsStarNormal (f 0) := by rw [hf0]; infer_instance
  have hne : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 := by
    rw [hf0, ContinuousLinearMap.modulus_zero, zero_pow two_ne_zero, sub_zero]; exact one_ne_zero
  have hcoeff : maclaurinCoeff f 1 = (1 : H →L[ℂ] H) := by
    rw [show f = fun z ↦ id z • (1 : H →L[ℂ] H) from rfl,
      maclaurinCoeff_smul_const differentiableOn_id (1 : H →L[ℂ] H) 1,
      show maclaurinCoeff id 1 = 1 by rw [maclaurinCoeff_one, deriv_id], one_smul]
  have hmem : (1 : ℝ) = ‖maclaurinCoeff f 1‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ := by
    rw [hcoeff, hf0, ContinuousLinearMap.modulus_zero, zero_pow two_ne_zero, sub_zero,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl, ContinuousLinearMap.norm_id,
      div_one]
  exact le_csSup (bddAbove_lambdaH_set H Subset.rfl) ⟨f, 1, le_rfl, hf, hsn, hne, hmem⟩

/-- Exact value `lambdaH H (shiftedDisk γ) = 1 / (1 + γ)` for `0 ≤ γ < 1` and nontrivial `H`. -/
theorem lambdaH_shiftedDisk (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    lambdaH H (shiftedDisk γ) = 1 / (1 + γ) := by
  have hball := ball_zero_one_subset_shiftedDisk hγ0 hγ1
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun r ⟨f, n, hn, hf, _, hne, hr⟩ ↦ ?_) (by positivity)
    rw [hr]
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
      ((norm_maclaurinCoeff_shiftedDisk_le_of_isStarNormal hγ0 hγ1 hf hn).trans_eq (by ring))
  · let f : ℂ → H →L[ℂ] H := fun z ↦ (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) • (1 : H →L[ℂ] H)
    have hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f :=
      ⟨((differentiableOn_id.const_mul _).add_const _).smul_const _, fun z hz ↦ by
        rw [norm_smul_one_clm]; exact ((mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hz).le⟩
    have hf0 : f 0 = (γ : ℂ) • (1 : H →L[ℂ] H) := by simp [f]
    obtain ⟨hsn0, hmod0⟩ := isStarNormal_and_defect_smul_one (H := H) (γ : ℂ)
    have hsn : IsStarNormal (f 0) := hf0 ▸ hsn0
    have hmod : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 = ((1 - γ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [hf0, hmod0, Complex.norm_of_nonneg hγ0]
    have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
    have hne : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0
      rw [hmod, norm_smul_one_clm, Complex.norm_of_nonneg h1γ2.le, norm_zero] at this; linarith
    have hcoeff : maclaurinCoeff f 1 = ((1 - γ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [maclaurinCoeff_one]
      exact (by simpa [f] using (((hasDerivAt_id (0 : ℂ)).const_mul
        ((1 - γ : ℝ) : ℂ)).add_const (γ : ℂ)).smul_const (1 : H →L[ℂ] H) :
        HasDerivAt f (((1 - γ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) 0).deriv
    have hval : 1 / (1 + γ) =
        ‖maclaurinCoeff f 1‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ := by
      rw [hcoeff, hmod, norm_smul_one_clm, norm_smul_one_clm,
        Complex.norm_of_nonneg (sub_nonneg.mpr hγ1.le), Complex.norm_of_nonneg h1γ2.le]
      field_simp [h1γ2.ne', (by linarith : 1 + γ ≠ 0)]; ring
    exact le_csSup (bddAbove_lambdaH_set H hball) ⟨f, 1, le_rfl, hf, hsn, hne, hval⟩

/-- Liouville vanishing `lambdaH H Set.univ = 0` on the entire complex plane. -/
theorem lambdaH_univ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : lambdaH H Set.univ = 0 := by
  refine le_antisymm ?_ (lambdaH_nonneg H Set.univ)
  refine Real.sSup_le (fun r ⟨f, n, hn, hf, _, _, hr⟩ ↦ ?_) le_rfl
  have hbd : Bornology.IsBounded (Set.range f) :=
    (Metric.isBounded_closedBall (x := (0 : H →L[ℂ] H)) (r := 1)).subset
      (fun _ ⟨w, hw⟩ ↦ hw ▸ mem_closedBall_zero_iff.mpr (hf.2 w (mem_univ w)))
  have hconst : ∀ z : ℂ, f z = f 0 := fun z ↦
    (differentiableOn_univ.mp hf.1).apply_eq_apply_of_bounded hbd z 0
  have hf1 : maclaurinCoeff f n = 0 := by
    rw [maclaurinCoeff_congr (fun z _ ↦ hconst z) n, maclaurinCoeff_const,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rw [hr, hf1, norm_zero, zero_div]

/-- Strict positivity `0 < lambdaH H Ω` on every proper simply connected domain `Ω ⊇ B(0, 1)`. -/
theorem lambdaH_pos (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) : 0 < lambdaH H Ω := by
  obtain ⟨g, hgbij, hgdiff, hgderiv⟩ := TauCeti.riemannMapping hΩo hΩs hΩ
  let a : ℂ := g 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hgbij.mapsTo (hball (mem_ball_self zero_lt_one)))
  let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  let h : ℂ → ℂ := φ ∘ g
  have hφ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hh_diff : DifferentiableOn ℂ h Ω := hφ_diff.comp hgdiff hgbij.mapsTo
  have hh_maps : MapsTo h Ω (ball 0 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hgbij.mapsTo
  let f : ℂ → H →L[ℂ] H := fun z ↦ h z • (1 : H →L[ℂ] H)
  have hf : IsUnitBallHolomorphicOn Ω f := ⟨hh_diff.smul_const _, fun z hz ↦ by
    rw [norm_smul_one_clm]; exact (mem_ball_zero_iff.mp (hh_maps hz)).le⟩
  have hf0 : f 0 = 0 := by simp [f, h, φ, a]
  have hsn : IsStarNormal (f 0) := by rw [hf0]; infer_instance
  have hne : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 := by
    rw [hf0, ContinuousLinearMap.modulus_zero, zero_pow two_ne_zero, sub_zero]; exact one_ne_zero
  have hd_φ : deriv φ a ≠ 0 := by
    have h1a := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (mem_ball_zero_iff.mpr ha)
      (mem_ball_zero_iff.mpr ha)
    rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a a h1a).deriv]
    exact div_ne_zero h1a (pow_ne_zero 2 h1a)
  have hd_h0 : deriv h 0 ≠ 0 := by
    have hdg :=
      (hgdiff.differentiableAt (hΩo.mem_nhds (hball (mem_ball_self zero_lt_one)))).hasDerivAt
    have hdφ :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha))).hasDerivAt
    rw [show deriv h 0 = deriv φ a * deriv g 0 from (hdφ.comp 0 hdg).deriv]
    exact mul_ne_zero hd_φ (hgderiv 0 (hball (mem_ball_self zero_lt_one)))
  have hcoeff1 : maclaurinCoeff f 1 = deriv h 0 • (1 : H →L[ℂ] H) := by
    rw [maclaurinCoeff_one]
    exact ((hh_diff.differentiableAt
      (hΩo.mem_nhds (hball (mem_ball_self zero_lt_one)))).hasDerivAt.smul_const
      (1 : H →L[ℂ] H)).deriv
  have hpos : 0 < ‖maclaurinCoeff f 1‖ / ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ := by
    rw [hcoeff1, hf0, ContinuousLinearMap.modulus_zero, zero_pow two_ne_zero, sub_zero,
      norm_smul_one_clm,
      show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl, ContinuousLinearMap.norm_id,
      div_one]
    exact norm_pos_iff.mpr hd_h0
  exact hpos.trans_le (le_csSup (bddAbove_lambdaH_set H hball) ⟨f, 1, le_rfl, hf, hsn, hne, rfl⟩)

/-- **Necessity of `IsStarNormal (f 0)`** on `ℓ²(ℕ)`: without normality of `f 0`, the ratio
`‖maclaurinCoeff f 1‖ / ‖1 - (f 0).modulus ^ 2‖` is unbounded over unit-ball holomorphic functions
on `B(0, 1)` (witnessed using the unilateral shift). -/
theorem unbounded_coeff_ratio_without_isStarNormal_l2 (M : ℝ) :
    ∃ (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f ∧
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - (f 0).modulus ^ 2 ≠ 0 ∧
      M < ‖maclaurinCoeff f 1‖ /
        ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - (f 0).modulus ^ 2‖ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hS_mem : ∀ x : H, Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else x (n - 1)) 2 := fun x ↦ by
    refine memℓp_gen ?_
    have hcomp : ((fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else x (n - 1)‖ ^ (2 : ENNReal).toReal) ∘
        Nat.succ) = fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal := funext fun n ↦ by simp
    refine (Nat.succ_injective.summable_iff
      (f := fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else x (n - 1)‖ ^ (2 : ENNReal).toReal)
      fun n hn ↦ ?_).mp (hcomp.symm ▸ x.2.summable hp2)
    cases n with
    | zero => simp
    | succ m => exact absurd ⟨m, rfl⟩ hn
  let S_lm : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then 0 else x (n - 1), hS_mem x⟩
      map_add' := fun x y ↦ by
        ext n; cases n with
        | zero => change (0 : ℂ) = 0 + 0; simp
        | succ m => change x m + y m = x m + y m; rfl
      map_smul' := fun c x ↦ by
        ext n; cases n with
        | zero => change (0 : ℂ) = c * 0; simp
        | succ m => change c * x m = c * x m; rfl }
  let S : H →L[ℂ] H := S_lm.mkContinuous 1 fun x ↦ by
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp2,
      lp.norm_rpow_eq_tsum hp2, lp.norm_rpow_eq_tsum hp2]
    have h1 : (fun i : ℕ ↦ ‖S_lm x i‖ ^ (2 : ENNReal).toReal) =
        fun i : ℕ ↦ ‖if i = 0 then (0 : ℂ) else x (i - 1)‖ ^ (2 : ENNReal).toReal := rfl
    rw [h1, ((hS_mem x).summable hp2).tsum_eq_zero_add]; simp
  have hS_apply : ∀ (x : H) (n : ℕ), S x n = if n = 0 then 0 else x (n - 1) := fun _ _ ↦ rfl
  have hS_inner : ∀ x y : H, ⟪S x, S y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    have hsum : Summable fun n : ℕ ↦ ⟪S x n, S y n⟫_ℂ := lp.summable_inner (S x) (S y)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hsum.tsum_eq_zero_add]; simp [hS_apply]
  have hS_adj_comp : ContinuousLinearMap.adjoint S ∘L S = 1 :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hS_inner]; rfl
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; simp
  let P₀ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  have hP₀_orth : ∀ x : H, ⟪S x, e₀⟫_ℂ = 0 := fun x ↦ by
    have hsum : Summable fun n : ℕ ↦ ⟪S x n, e₀ n⟫_ℂ := lp.summable_inner (S x) e₀
    rw [lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
    simp only [hS_apply, ↓reduceIte, inner_zero_left, zero_add]
    exact (tsum_congr fun n ↦ by simp [e₀, lp.single_apply]).trans tsum_zero
  let δ : ℝ := min (1 / 2) (1 / (max M 0 ^ 2 + 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let A₀ : H →L[ℂ] H := (Real.sqrt (1 - δ) : ℂ) • S; let A₁ : H →L[ℂ] H := (Real.sqrt δ : ℂ) • P₀
  let f : ℂ → H →L[ℂ] H := fun z ↦ A₀ + z • A₁
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f := by
    refine ⟨(differentiableOn_const _).add (differentiableOn_id.smul_const _), fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have horth : RCLike.re ⟪A₀ x, (z • A₁) x⟫_ℂ = 0 := by
      simp only [A₀, A₁, P₀, smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_left,
        inner_smul_right, show (innerSL ℂ e₀) x = ⟪e₀, x⟫_ℂ from rfl, hP₀_orth x, mul_zero,
        RCLike.zero_re]
    rw [show f z x = A₀ x + (z • A₁) x by simp [f], norm_add_sq (𝕜 := ℂ), horth, mul_zero,
      add_zero]
    have hA0_sq : ‖A₀ x‖ ^ 2 = (1 - δ) * ‖x‖ ^ 2 := by
      have hSn : ‖S x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hS_inner]
      rw [show A₀ x = (Real.sqrt (1 - δ) : ℂ) • S x from rfl, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by linarith), hSn]
    have hA1_sq : ‖(z • A₁) x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
      rw [show (z • A₁) x = (z * (Real.sqrt δ : ℂ) * ⟪e₀, x⟫_ℂ) • e₀ by
          rw [smul_apply, show A₁ x = (Real.sqrt δ : ℂ) • (⟪e₀, x⟫_ℂ • e₀) from rfl,
            smul_smul, smul_smul],
        norm_smul, he₀_norm, mul_one, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hin_le : ‖⟪e₀, x⟫_ℂ‖ ≤ ‖x‖ := (norm_inner_le_norm e₀ x).trans_eq (by rw [he₀_norm]; ring)
      calc (‖z‖ * Real.sqrt δ * ‖⟪e₀, x⟫_ℂ‖) ^ 2 ≤ (1 * Real.sqrt δ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right
              (mem_ball_zero_iff.mp hz).le (Real.sqrt_nonneg _)) hin_le (norm_nonneg _)
              (by positivity)) 2
        _ = δ * ‖x‖ ^ 2 := by rw [one_mul, mul_pow, Real.sq_sqrt hδ0.le]
    nlinarith [hA0_sq, hA1_sq]
  have hadj_A0 : ContinuousLinearMap.adjoint A₀ =
      (Real.sqrt (1 - δ) : ℂ) • ContinuousLinearMap.adjoint S :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_left, smul_apply,
        inner_smul_right, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
      congr 1; exact (ContinuousLinearMap.adjoint_inner_right S y x).symm
  have hmod : (f 0).modulus ^ 2 = ((1 - δ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      show f 0 = A₀ by simp [f], hadj_A0]
    exact ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, smul_apply, smul_apply, map_smul, smul_smul,
        ← ContinuousLinearMap.comp_apply,
        show ContinuousLinearMap.adjoint S ∘L S = 1 from hS_adj_comp, one_apply_eq_self,
        ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith)]; rfl
  have hdef_eq : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 = (δ : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hmod]; exact ContinuousLinearMap.ext fun x ↦ by
      rw [sub_apply, smul_apply, one_apply_eq_self]
      change x - ((1 - δ : ℝ) : ℂ) • x = (δ : ℂ) • x
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
  have hdef_norm : ‖(1 : H →L[ℂ] H) - (f 0).modulus ^ 2‖ = δ := by
    rw [hdef_eq, norm_smul_one_clm, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have hne : (1 : H →L[ℂ] H) - (f 0).modulus ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hdef_norm; linarith
  have hc1 : maclaurinCoeff f 1 = A₁ := by
    rw [maclaurinCoeff_one]
    exact (by simpa [f] using ((hasDerivAt_id (0 : ℂ)).smul_const A₁).const_add A₀ :
      HasDerivAt f A₁ 0).deriv
  have hA1_norm : Real.sqrt δ ≤ ‖A₁‖ := by
    have h1 := A₁.le_opNorm e₀
    have hAe0 : ‖A₁ e₀‖ = Real.sqrt δ := by
      rw [show A₁ e₀ = (Real.sqrt δ : ℂ) • (⟪e₀, e₀⟫_ℂ • e₀) from rfl,
        inner_self_eq_norm_sq_to_K, he₀_norm, norm_smul, norm_smul, he₀_norm]
      simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rwa [he₀_norm, mul_one, hAe0] at h1
  refine ⟨f, hf, hne, ?_⟩
  rw [hdef_norm, hc1]
  have hlt : M * δ < Real.sqrt δ := by
    have hsq : (max M 0) ^ 2 * δ < 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (1 / (max M 0 ^ 2 + 2)))
        (sq_nonneg (max M 0))).trans_lt (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)
    calc M * δ ≤ max M 0 * δ := mul_le_mul_of_nonneg_right (le_max_left M 0) hδ0.le
      _ < Real.sqrt δ := by
          rw [← sq_lt_sq₀ (mul_nonneg (le_max_right M 0) hδ0.le) (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hδ0.le]
          nlinarith [mul_pos hδ0 (show 0 < 1 - max M 0 ^ 2 * δ by linarith)]
  exact (lt_div_iff₀ hδ0).mpr (hlt.trans_le hA1_norm)

end LambdaH

/-! ### Section 7: Background Bohr and Rogosinski Theorems and Smooth Derivative Condition -/

section BackgroundTheorems

/-- **Classical Bohr inequality** on the open unit disk: `opBohrMajorant f r ≤ 1` for
`0 ≤ r ≤ 1 / 3`. -/
theorem theoremA_bohr {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    opBohrMajorant f r ≤ 1 := by
  rw [opBohrMajorant_eq_bohrMajorantSum]
  exact (Complex.isDiskSchur_iff.mpr ⟨hf, hbd⟩).bohrMajorantSum_le_one hr

/-- Sharpness of the classical Bohr radius `1 / 3` on `B(0, 1)`. -/
theorem theoremA_sharpness {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1) ∧ 1 < opBohrMajorant f r := by
  obtain ⟨f, hfs, hlt_bd, hlt⟩ := Complex.exists_isDiskSchur_one_lt_bohrMajorantSum hr
  exact ⟨f, hfs.differentiableOn, hlt_bd, by rwa [opBohrMajorant_eq_bohrMajorantSum]⟩

/-- **Classical Rogosinski partial-sum inequality** on the closed disk `‖z‖ ≤ 1 / 2`. -/
theorem theoremB_rogosinski {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (N : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) :
    ‖∑ n ∈ Finset.range N, maclaurinCoeff f n * z ^ n‖ ≤ 1 := by
  have h := (Complex.isDiskSchur_iff.mpr ⟨hf, hbd⟩).norm_taylorPartialSum_le_one N hz
  simpa only [Complex.taylorPartialSum_def, maclaurinCoeff_eq_taylorCoeffZero] using h

/-- Sharpness of the classical Rogosinski radius `1 / 2` on `B(0, 1)`. -/
theorem theoremB_sharpness {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖∑ n ∈ Finset.range 2, maclaurinCoeff f n * z ^ n‖ := by
  obtain ⟨f, z, hdiff, hlt_bd, hzr, hlt⟩ :=
    Complex.exists_norm_lt_one_and_one_lt_norm_taylorPartialSum hr
  exact ⟨f, z, hdiff, hlt_bd, hzr,
    by simpa only [Complex.taylorPartialSum_def, maclaurinCoeff_eq_taylorCoeffZero] using hlt⟩

/-- **Generalized weighted `p`-Bohr inequality on `shiftedDisk γ`** for `p ∈ [1, 2]` and
scalar-initial operator contractions `maclaurinCoeff f 0 = a₀ • 1`. -/
theorem theoremD_generalized_bohr_shiftedDisk {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p γ r : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {φ : ℕ → ℝ → ℝ} (hφ0 : 0 ≤ φ 0 r)
    (hφ_nn : ∀ n : ℕ, 0 ≤ φ (n + 1) r) (hφ_sum : Summable fun n : ℕ ↦ φ (n + 1) r)
    (hr_cond : (2 / p) * ∑' n : ℕ, φ (n + 1) r ≤ (1 + γ) * φ 0 r)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) :
    φ 0 r * ‖maclaurinCoeff f 0‖ ^ p +
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r ≤ φ 0 r := by
  have hp_pos : 0 < p := by linarith [hp.1]
  rcases subsingleton_or_nontrivial H with _ | _
  · simp [Subsingleton.elim (maclaurinCoeff f _) 0, Real.zero_rpow hp_pos.ne', hφ0]
  · have hball := ball_zero_one_subset_shiftedDisk hγ0 hγ1
    have hf0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
    have ha_norm : ‖maclaurinCoeff f 0‖ = ‖a₀‖ := by rw [ha₀, norm_smul_one_clm]
    have ha_le : ‖a₀‖ ≤ 1 := by
      have h1 := hf.2 0 (zero_mem_shiftedDisk hγ0 hγ1); rwa [hf0, norm_smul_one_clm] at h1
    have hcoeff : ∀ n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ≤ (1 - ‖a₀‖ ^ 2) / (1 + γ) := fun n ↦ by
      have hle := norm_maclaurinCoeff_le_lambdaH_mul hball hf ha₀ (Nat.succ_pos n)
      rwa [lambdaH_shiftedDisk H hγ0 hγ1, one_div, inv_mul_eq_div] at hle
    have htail : ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r ≤
        ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * ∑' n : ℕ, φ (n + 1) r := by
      have h1 : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r :=
        (hφ_sum.mul_left ((1 - ‖a₀‖ ^ 2) / (1 + γ))).of_nonneg_of_le
          (fun n ↦ mul_nonneg (norm_nonneg _) (hφ_nn n))
          (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff n) (hφ_nn n))
      calc ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r
          ≤ ∑' n : ℕ, ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * φ (n + 1) r :=
            h1.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff n) (hφ_nn n))
              (hφ_sum.mul_left ((1 - ‖a₀‖ ^ 2) / (1 + γ)))
        _ = ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * ∑' n : ℕ, φ (n + 1) r := tsum_mul_left
    have hsum_le : ∑' n : ℕ, φ (n + 1) r ≤ (p / 2) * ((1 + γ) * φ 0 r) := by
      have := mul_le_mul_of_nonneg_left hr_cond (div_nonneg hp_pos.le two_pos.le)
      rwa [← mul_assoc, show (p / 2) * (2 / p) = 1 by field_simp [hp_pos.ne'], one_mul] at this
    have h1a2 : 0 ≤ (1 - ‖a₀‖ ^ 2) / (1 + γ) :=
      div_nonneg (by nlinarith [norm_nonneg a₀, ha_le]) (by linarith)
    have hbound : φ 0 r * ‖a₀‖ ^ p + ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * ((p / 2) * ((1 + γ) * φ 0 r)) =
        φ 0 r * (‖a₀‖ ^ p + (p / 2) * (1 - ‖a₀‖ ^ 2)) := by
      field_simp [(by linarith : 1 + γ ≠ 0)]
    have hAMGM : ‖a₀‖ ^ p + (p / 2) * (1 - ‖a₀‖ ^ 2) ≤ 1 := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ p / 2)
        (by linarith [hp.2] : 0 ≤ 1 - p / 2) (sq_nonneg ‖a₀‖) zero_le_one (by ring)
      conv_lhs at hgm => rw [← Real.rpow_two ‖a₀‖, ← Real.rpow_mul (norm_nonneg a₀),
        show (2 : ℝ) * (p / 2) = p by ring]
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      calc ‖a₀‖ ^ p + (p / 2) * (1 - ‖a₀‖ ^ 2)
          ≤ (p / 2 * ‖a₀‖ ^ 2 + (1 - p / 2)) + (p / 2) * (1 - ‖a₀‖ ^ 2) := add_le_add_left hgm _
        _ = 1 := by ring
    calc φ 0 r * ‖maclaurinCoeff f 0‖ ^ p + ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r
        ≤ φ 0 r * ‖a₀‖ ^ p + ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * ∑' n : ℕ, φ (n + 1) r := by
          rw [ha_norm]; exact add_le_add le_rfl htail
      _ ≤ φ 0 r * ‖a₀‖ ^ p + ((1 - ‖a₀‖ ^ 2) / (1 + γ)) * ((p / 2) * ((1 + γ) * φ 0 r)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le h1a2)
      _ = φ 0 r * (‖a₀‖ ^ p + (p / 2) * (1 - ‖a₀‖ ^ 2)) := hbound
      _ ≤ φ 0 r * 1 := mul_le_mul_of_nonneg_left hAMGM hφ0
      _ = φ 0 r := mul_one _

/-- **Operator Bohr inequality on `shiftedDisk γ`** for scalar-initial contractions
`maclaurinCoeff f 0 = a₀ • 1` on `0 ≤ r ≤ (1 + γ) / (3 + γ)`. -/
theorem theoremC_bohr_shiftedDisk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (3 + γ)) : opBohrMajorant f r ≤ 1 := by
  have hr1 : r < 1 := hr.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hf1 := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  have hsum : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun n ↦ (pow_succ' r n).symm
  have hcond : (2 / (1 : ℝ)) * (∑' n : ℕ, r ^ (n + 1)) ≤ (1 + γ) * r ^ 0 := by
    rw [show (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n from funext (pow_succ' r),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, pow_zero, mul_one, div_one, ← div_eq_mul_inv,
      mul_div_assoc', div_le_iff₀ (sub_pos.mpr hr1)]
    linarith [(le_div_iff₀ (by linarith : 0 < 3 + γ)).mp hr]
  have hD := theoremD_generalized_bohr_shiftedDisk (p := 1) (φ := fun n t ↦ t ^ n)
    ⟨le_rfl, one_le_two⟩ hγ0 hγ1 (by simp) (fun n ↦ pow_nonneg hr0 (n + 1)) hsum hcond hf ha₀
  rwa [opBohrMajorant_eq_norm_zero_add_tsum hf1 hr0 hr1, ← maclaurinCoeff_zero f,
    ← Real.rpow_one ‖maclaurinCoeff f 0‖, ← one_mul (‖maclaurinCoeff f 0‖ ^ (1 : ℝ)), ← pow_zero r]

/-- Sharpness of the Bohr radius `(1 + γ) / (3 + γ)` on `shiftedDisk γ` for scalar-initial
operator contractions. -/
theorem theoremC_sharpness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr1 : (1 + γ) / (3 + γ) < r) (hr2 : r < 1) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧ 1 < opBohrMajorant f r := by
  let g : ℝ → ℝ := fun a ↦
    ((1 - γ) / (1 - a * γ) ^ 2) * (a + 1) * r / (1 - a * (1 - γ) / (1 - a * γ) * r) -
      (1 + γ) / (1 - a * γ)
  have hden1 : (1 - (1 : ℝ) * γ) ≠ 0 := by linarith
  have hden1sq : (1 - (1 : ℝ) * γ) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hden2 : (1 - (1 : ℝ) * (1 - γ) / (1 - 1 * γ) * r) ≠ 0 := by
    rw [one_mul, one_mul, div_self (by linarith : 1 - γ ≠ 0), one_mul]; linarith
  have hcont : ContinuousAt g 1 := by
    have hc1 : ContinuousAt (fun a : ℝ ↦ 1 - a * γ) 1 :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    exact ((((continuousAt_const.div (hc1.pow 2) hden1sq).mul
      (continuousAt_id.add continuousAt_const)).mul continuousAt_const).div
      (continuousAt_const.sub (((continuousAt_id.mul continuousAt_const).div hc1 hden1).mul
        continuousAt_const)) hden2).sub (continuousAt_const.div hc1 hden1)
  have hg1 : 0 < g 1 := by
    rw [show g 1 = (2 * r / (1 - r) - (1 + γ)) / (1 - γ) by
      dsimp [g]; rw [one_mul, one_mul, div_self (by linarith : 1 - γ ≠ 0), one_mul]
      field_simp [(by linarith : 1 - γ ≠ 0)]; ring]
    have h3r : (1 + γ) * (1 - r) < 2 * r := by
      linarith [(div_lt_iff₀ (by linarith : 0 < 3 + γ)).mp hr1]
    exact div_pos (sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hr2)).mpr h3r)) (sub_pos.mpr hγ1)
  obtain ⟨a, ⟨ha_lo, ha1⟩, hga⟩ := (nhdsLT_neBot (1 : ℝ)).nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT hγ1)
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hg1))
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have haγ_pos : 0 < 1 - a * γ := by nlinarith
  have hr_pos : 0 < r := (div_pos (by linarith) (by linarith) : 0 < (1 + γ) / (3 + γ)).trans hr1
  refine ⟨shiftedMoebiusOp γ a, (((a - γ) / (1 - a * γ) : ℝ) : ℂ),
    isUnitBallHolomorphicOn_shiftedMoebiusOp hγ1 ha_abs, ?_,
    maclaurinCoeff_shiftedMoebiusOp_zero, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ha_lo.le) haγ_pos.le),
      div_lt_one haγ_pos]; nlinarith
  · rw [opBohrMajorant_shiftedMoebiusOp hγ0 hγ1 ha_lo.le ha1 hr_pos.le hr2]
    have hqr_ne : 1 - a * (1 - γ) / (1 - a * γ) * r ≠ 0 := by
      have hq1 : a * (1 - γ) / (1 - a * γ) ≤ 1 := (div_le_one haγ_pos).mpr (by nlinarith)
      nlinarith [mul_le_of_le_one_left hr_pos.le hq1]
    have hdiff : (a - γ) / (1 - a * γ) + ((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2) * r /
        (1 - a * (1 - γ) / (1 - a * γ) * r) - 1 = (1 - a) * g a := by
      dsimp [g]; field_simp [haγ_pos.ne', hqr_ne]; ring
    linarith [mul_pos (sub_pos.mpr ha1) hga]

/-- **Necessity of scalar initial operator `A₀ = a₀ I`** on `ℂ²`: for any `0 ≤ γ < 1` and
`0 < r < 1`, there exists a unit-ball holomorphic operator map `f` on `shiftedDisk γ` (with
nonscalar `f 0`) satisfying `1 < opBohrMajorant f r`. -/
theorem exists_counterexample_nonscalar_a0_finTwo {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ f : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ 1 < opBohrMajorant f r := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : H := EuclideanSpace.single 1 (1 : ℂ)
  have horth_basis := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth_basis.1 0
  have he₁ : ‖e₁‖ = 1 := horth_basis.1 1
  have he_orth : ⟪e₀, e₁⟫_ℂ = 0 := horth_basis.2 (by decide)
  let P₀ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  let P₁ : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₁
  have hP₁_norm : ‖P₁‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, show P₁ x = ⟪e₁, x⟫_ℂ • e₁ from rfl, norm_smul, he₁, mul_one]
      exact (norm_inner_le_norm e₁ x).trans_eq (by rw [he₁, one_mul])
    · have hPe₁ : ‖P₁ e₁‖ = 1 := by simp [P₁, inner_self_eq_norm_sq_to_K, he₁]
      simpa [he₁, hPe₁] using P₁.le_opNorm e₁
  let f : ℂ → H →L[ℂ] H := fun z ↦ P₀ + (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) • P₁
  have hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f := by
    refine ⟨(differentiableOn_const _).add
      (((differentiableOn_id.const_mul _).add_const _).smul_const _), fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have haff : ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ ^ 2 ≤ 1 := by
      have h1 := ((mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hz).le
      nlinarith [norm_nonneg (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ))]
    have horth : RCLike.re ⟪P₀ x, ((((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) • P₁) x⟫_ℂ = 0 := by
      simp only [P₀, P₁, smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_left,
        inner_smul_right, show (innerSL ℂ e₀) x = ⟪e₀, x⟫_ℂ from rfl,
        show (innerSL ℂ e₁) x = ⟪e₁, x⟫_ℂ from rfl, he_orth, mul_zero, RCLike.zero_re]
    rw [show f z x = P₀ x + ((((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) • P₁) x by simp [f],
      norm_add_sq (𝕜 := ℂ), horth, mul_zero, add_zero]
    have h0_coord : ‖P₀ x‖ = ‖x.ofLp 0‖ := by
      have hin : ⟪e₀, x⟫_ℂ = x.ofLp 0 := by
        dsimp [e₀]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [show P₀ x = ⟪e₀, x⟫_ℂ • e₀ from rfl, norm_smul, he₀, mul_one, hin]
    have h1_coord : ‖((((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) • P₁) x‖ =
        ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖ * ‖x.ofLp 1‖ := by
      have hin : ⟪e₁, x⟫_ℂ = x.ofLp 1 := by
        dsimp [e₁]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [smul_apply, show P₁ x = ⟪e₁, x⟫_ℂ • e₁ from rfl, smul_smul, norm_smul, he₁, mul_one,
        norm_mul, hin]
    rw [h0_coord, h1_coord, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖x.ofLp 1‖]
  have hf0_norm : ‖f 0‖ = 1 := by
    refine le_antisymm (hf.2 0 (zero_mem_shiftedDisk hγ0 hγ1)) ?_
    have hP1e0 : P₁ e₀ = 0 := by
      simp [P₁, show ⟪e₁, e₀⟫_ℂ = 0 by rw [← inner_conj_symm, he_orth, map_zero]]
    have hfe₀ : ‖f 0 e₀‖ = 1 := by
      simp [f, add_apply, smul_apply, hP1e0, P₀, inner_self_eq_norm_sq_to_K, he₀]
    simpa [he₀, hfe₀] using (f 0).le_opNorm e₀
  have hf1_eq : maclaurinCoeff f 1 = ((1 - γ : ℝ) : ℂ) • P₁ := by
    rw [maclaurinCoeff_one]
    exact (by simpa [f] using (((((hasDerivAt_id (0 : ℂ)).const_mul
      ((1 - γ : ℝ) : ℂ)).add_const (γ : ℂ)).smul_const P₁).const_add P₀) :
      HasDerivAt f (((1 - γ : ℝ) : ℂ) • P₁) 0).deriv
  have hf1_norm : ‖maclaurinCoeff f 1‖ = 1 - γ := by
    rw [hf1_eq, norm_smul, hP₁_norm, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr hγ1.le)]
  have hdiff := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  have hge : ‖f 0‖ + ‖maclaurinCoeff f 1‖ * r ≤ opBohrMajorant f r := by
    rw [opBohrMajorant_eq_norm_zero_add_tsum hdiff hr0.le hr1]
    have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hdiff hr0.le hr1)
    simpa using add_le_add_right (hs1.le_tsum 0 fun k _ ↦ by positivity) ‖f 0‖
  refine ⟨f, hf, ?_⟩
  rw [hf0_norm, hf1_norm] at hge; linarith [mul_pos (sub_pos.mpr hγ1) hr0]

/-- **Sufficiency of the strict derivative inequality at a root `R`**: if `φ 0` and
`t ↦ ∑' n, φ (n + 1) t` have derivatives `d₀` and `d₁` at a root `R` of
`(2 / p) * ∑' n, φ (n + 1) R = (1 + γ) * φ 0 R` with `(1 + γ) * d₀ < (2 / p) * d₁`, then
`(1 + γ) * φ 0 t < (2 / p) * ∑' n, φ (n + 1) t` holds on `(R, R + ε)` for some `ε > 0`. -/
theorem eventually_strict_ineq_of_hasDerivAt_lt {φ : ℕ → ℝ → ℝ} {p γ R d₀ d₁ : ℝ}
    (hroot : (2 / p) * (∑' n : ℕ, φ (n + 1) R) = (1 + γ) * φ 0 R)
    (hd₀ : HasDerivAt (φ 0) d₀ R)
    (hd₁ : HasDerivAt (fun t ↦ ∑' n : ℕ, φ (n + 1) t) d₁ R)
    (hlt : (1 + γ) * d₀ < (2 / p) * d₁) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo R (R + ε),
      (1 + γ) * φ 0 t < (2 / p) * ∑' n : ℕ, φ (n + 1) t := by
  let G : ℝ → ℝ := fun t ↦ (2 / p) * (∑' n : ℕ, φ (n + 1) t) - (1 + γ) * φ 0 t
  have hG : HasDerivAt G ((2 / p) * d₁ - (1 + γ) * d₀) R :=
    (hd₁.const_mul (2 / p)).sub (hd₀.const_mul (1 + γ))
  have hev : ∀ᶠ t in 𝓝[>] R, 0 < slope G R t :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hG).2 (Ioi_mem_nhds (sub_pos.mpr hlt))
  obtain ⟨u, huR, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨u - R, sub_pos.mpr huR, fun t ht ↦ ?_⟩
  have ht' : t ∈ Set.Ioo R u := by rwa [add_sub_cancel] at ht
  have hsl : 0 < (G t - G R) / (t - R) := by simpa [slope_def_field] using hu ht'
  have hGt : 0 < G t - G R := (div_pos_iff_of_pos_right (sub_pos.mpr ht'.1)).mp hsl
  dsimp only [G] at hGt; linarith

/-- **Smooth counterexample to the converse of the strict derivative criterion**: for any
`p ∈ [1, 2]` and `0 ≤ γ < 1`, there exists a smooth non-negative weight sequence `φ` uniformly
summable on `[0, 1)` such that `(2 / p) * ∑' n, φ (n + 1) t < (1 + γ) * φ 0 t` on `[0, 1 / 2)`,
equality holds at `R = 1 / 2`, the weighted `p`-Bohr inequality holds on `shiftedDisk γ` for
`r ∈ [0, 1 / 2]`, and `(1 + γ) * φ 0 t < (2 / p) * ∑' n, φ (n + 1) t` holds on `(1 / 2, 1)`, yet
both `deriv (φ 0) (1 / 2)` and `∑' n, deriv (φ (n + 1)) (1 / 2)` vanish. -/
theorem exists_smooth_root_strict_right_deriv_eq_zero {p γ : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ ⊤ (φ n)) ∧ (∀ n : ℕ, ContinuousOn (φ n) (Set.Ico 0 1)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n t) ∧
      TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, φ n t)
        (fun t ↦ ∑' n : ℕ, φ n t) Filter.atTop (Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), (2 / p) * (∑' n : ℕ, φ (n + 1) t) < (1 + γ) * φ 0 t) ∧
      (2 / p) * (∑' n : ℕ, φ (n + 1) (1 / 2)) = (1 + γ) * φ 0 (1 / 2) ∧
      (∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, (1 + γ) * φ 0 t < (2 / p) * ∑' n : ℕ, φ (n + 1) t) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ (f : ℂ → ℂ →L[ℂ] ℂ) (a₀ : ℂ),
        IsUnitBallHolomorphicOn (shiftedDisk γ) f →
        maclaurinCoeff f 0 = a₀ • (1 : ℂ →L[ℂ] ℂ) →
        φ 0 r * ‖maclaurinCoeff f 0‖ ^ p +
          ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * φ (n + 1) r ≤ φ 0 r) ∧
      deriv (φ 0) (1 / 2) = 0 ∧ (∑' n : ℕ, deriv (φ (n + 1)) (1 / 2)) = 0 := by
  let φ : ℕ → ℝ → ℝ
    | 0 => fun _ ↦ 1
    | 1 => fun t ↦ (p * (1 + γ) / 2) * (1 + (t - 1 / 2) ^ 3)
    | _ + 2 => fun _ ↦ 0
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hcd : ∀ n : ℕ, ContDiff ℝ ⊤ (φ n) := fun n ↦ match n with
    | 0 => contDiff_const | 1 => by dsimp [φ]; fun_prop | _ + 2 => contDiff_const
  have hnn : ∀ n : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ n t := fun n t ht ↦ match n with
    | 0 => zero_le_one
    | 1 => mul_nonneg (by positivity) (by
        rw [show 1 + (t - 1 / 2) ^ 3 = (t + 1 / 2) * ((t - 1) ^ 2 + 3 / 4) by ring]
        exact mul_nonneg (by linarith [ht.1]) (by positivity))
    | _ + 2 => le_rfl
  have htsum_succ : ∀ t : ℝ, (∑' n : ℕ, φ (n + 1) t) = φ 1 t := fun t ↦ by
    rw [show (fun n : ℕ ↦ φ (n + 1) t) = fun n ↦ if n = 0 then φ 1 t else 0 from
      funext fun n ↦ by cases n <;> rfl, tsum_ite_eq]
  have hlhs : ∀ t : ℝ, (2 / p) * (∑' n : ℕ, φ (n + 1) t) =
      (1 + γ) * (1 + (t - 1 / 2) ^ 3) := fun t ↦ by
    rw [htsum_succ]; dsimp [φ]; field_simp [hp_pos.ne']
  have hlt_left : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      (2 / p) * (∑' n : ℕ, φ (n + 1) t) < (1 + γ) * φ 0 t := fun t ht ↦ by
    rw [hlhs]; dsimp [φ]
    have hu : t - 1 / 2 < 0 := sub_neg.mpr ht.2
    have hu3 : (t - 1 / 2) ^ 3 < 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_neg hu) hu
    nlinarith
  have hroot : (2 / p) * (∑' n : ℕ, φ (n + 1) (1 / 2)) = (1 + γ) * φ 0 (1 / 2) := by
    rw [hlhs]; dsimp [φ]; ring
  have hlt_right : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (1 + γ) * φ 0 t < (2 / p) * ∑' n : ℕ, φ (n + 1) t := fun t ht ↦ by
    rw [hlhs]; dsimp [φ]; nlinarith [pow_pos (sub_pos.mpr ht.1) 3]
  have hunif : TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, φ n t)
      (fun t ↦ ∑' n : ℕ, φ n t) Filter.atTop (Set.Ico 0 1) := by
    have hvan : ∀ n ≥ 2, ∀ t : ℝ, φ n t = 0 := by rintro (_ | _ | _) hn _ <;> [omega; omega; rfl]
    have hts : ∀ t : ℝ, (∑' n : ℕ, φ n t) = ∑ n ∈ Finset.range 2, φ n t := fun t ↦
      tsum_eq_sum fun n hn ↦ hvan n (by simp only [Finset.mem_range, not_lt] at hn; exact hn) t
    rw [tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN t _
    rw [hts t, Finset.sum_subset (Finset.range_mono hN) fun n _ hn2 ↦
      hvan n (by simp only [Finset.mem_range, not_lt] at hn2; exact hn2) t, dist_self]; exact hε
  refine ⟨φ, hcd, fun n ↦ (hcd n).continuous.continuousOn, hnn, hunif, hlt_left, hroot, hlt_right,
    fun r hr f a₀ hf ha₀ ↦ ?_, deriv_const (1 / 2 : ℝ) (1 : ℝ), ?_⟩
  · have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
    have hsum_r : Summable fun n : ℕ ↦ φ (n + 1) r :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        cases n <;> [exact absurd (Finset.mem_singleton_self 0) hn; rfl]
    have hcond_r : (2 / p) * (∑' n : ℕ, φ (n + 1) r) ≤ (1 + γ) * φ 0 r := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hroot.le
      · exact (hlt_left r ⟨hr.1, hlt⟩).le
    exact theoremD_generalized_bohr_shiftedDisk hp hγ0 hγ1 (hnn 0 r hr_Ico)
      (fun n ↦ hnn (n + 1) r hr_Ico) hsum_r hcond_r hf ha₀
  · have hd1 : deriv (φ 1) (1 / 2) = 0 := by
      have hd_sub : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3) 0 (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).fun_pow 3
      exact (by simpa [φ] using (hd_sub.const_add 1).const_mul (p * (1 + γ) / 2) :
        HasDerivAt (φ 1) 0 (1 / 2)).deriv
    have hd_all : ∀ n : ℕ, deriv (φ (n + 1)) (1 / 2) = 0 := fun n ↦ by
      cases n <;> [exact hd1; exact deriv_const (1 / 2 : ℝ) (0 : ℝ)]
    simp_rw [hd_all, tsum_zero]

end BackgroundTheorems

end Papers.arxiv_2411_04000

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-eddine Toutlini, Abdelaziz Beljadid, and
   Azzeddine Soulaïmani, "A semi-implicit second-order temporal scheme for solving the pressure
   head-based form of Richards' and advection-dispersion equations", arXiv:2404.03603 (v3),
   https://arxiv.org/abs/2404.03603. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Temporal Scheme Consistency and Truncation Error Analysis

Formalization under standard Lean axioms of the $(\delta, \mu)$ two-step discretization family
and Appendix A truncation error analysis from Nour-eddine Toutlini, Abdelaziz Beljadid, and
Azzeddine Soulaïmani, *A semi-implicit second-order temporal scheme for solving the pressure
head-based form of Richards' and advection-dispersion equations* (`arXiv:2404.03603v3`, CC0 1.0
Universal, <https://arxiv.org/abs/2404.03603>).

## Main declarations

- `deltaMuMultistep`, `scaleLinearMultistep`, `deltaMuMultistep_bdf2_eq`,
  `rhoPoly_deltaMuMultistep_bdf2`, `sigmaPoly_deltaMuMultistep_bdf2`, `sbdf2Multistep`,
  `cn2Multistep`, `leapfrogMultistep`, `multistepDefect_cn2Multistep_eq_thetaWeight`,
  `errorConstant_zero_deltaMuMultistep`, `errorConstant_one_deltaMuMultistep`,
  `errorConstant_two_deltaMuMultistep`, `errorConstant_three_deltaMuMultistep`,
  `isConsistentOfOrder_two_deltaMuMultistep`, `isZeroStable_deltaMu_bdf2`,
  `isMultistepAStable_deltaMu_bdf2`, `norm_multistepDefect_deltaMuMultistep_le`.
- `centeredTimeDiff`, `centeredRHSCombo`, `deltaMuCenteredThirdCoeff`,
  `deltaMuCenteredThirdCoeff_eq`, `centeredTimeDiff_mul_eq_multistepDefect`,
  `abs_centeredTimeDiff_sub_deriv_le`, `abs_centeredTimeDiff_sub_taylor3_le`,
  `centeredWeightSum_eq_one`, `centeredLinearMoment_eq_zero`, `centeredQuadMoment_eq`,
  `abs_centeredRHSCombo_sub_eval_le`, `abs_centeredRHSCombo_sub_taylor2_le`,
  `abs_deltaMu_ode_truncation_le`.
- `silf2TimeDiff`, `silf2StabilizedAvg`, `silf2TimeDiff_eq_centeredTimeDiff_zero`,
  `abs_silf2TimeDiff_sub_deriv_le`, `abs_silf2StabilizedAvg_sub_eval_le`,
  `abs_silf2StabilizedAvg_sub_taylor2_le`.

## Source correspondence

- `Docts/timediscrete.tex` (lines 1–14, Eqs. (3.8)–(3.9), and lines 80–105, Eq. (3.14)):
  `deltaMuMultistep`, `deltaMuMultistep_bdf2_eq`, `sbdf2Multistep`, `cn2Multistep`,
  `leapfrogMultistep`, `isConsistentOfOrder_two_deltaMuMultistep`,
  `norm_multistepDefect_deltaMuMultistep_le`.
- `Docts/TError.tex` (Appendix A, compiled lines 62–125, Eqs. (A.1)–(A.4)): `centeredTimeDiff`,
  `centeredRHSCombo`, `deltaMuCenteredThirdCoeff`, `deltaMuCenteredThirdCoeff_eq`,
  `abs_centeredTimeDiff_sub_deriv_le`, `abs_centeredTimeDiff_sub_taylor3_le`,
  `centeredWeightSum_eq_one`, `centeredLinearMoment_eq_zero`, `centeredQuadMoment_eq`,
  `abs_centeredRHSCombo_sub_eval_le`, `abs_centeredRHSCombo_sub_taylor2_le`,
  `abs_deltaMu_ode_truncation_le`.
- `Docts/TError.tex` (compiled lines 127–145, Eq. (A.7)): `silf2TimeDiff`, `silf2StabilizedAvg`,
  `silf2TimeDiff_eq_centeredTimeDiff_zero`, `abs_silf2TimeDiff_sub_deriv_le`,
  `abs_silf2StabilizedAvg_sub_eval_le`, `abs_silf2StabilizedAvg_sub_taylor2_le`.

## Formalization notes

Two typographical statement discrepancies in compiled Appendix A (`Docts/TError.tex`) are repaired
in the higher-order Taylor theorems (neither affects the $O(\Delta t^2)$ consistency conclusions):
1. `Docts/TError.tex:120-121`: the $\Delta t^2$ factor in $[A(\varphi(t_{n+\delta}))]$ prints
   $(F'(\varphi(t_{n+\delta})) + F''(\varphi(t_{n+\delta})))$, omitting $\varphi''(t_{n+\delta})$
   on $F'$ and $(\varphi'(t_{n+\delta}))^2$ on $F''$; repaired in
   `abs_centeredRHSCombo_sub_taylor2_le` (`centeredRHSCombo_const_ne_unweighted_deriv_sum`).
2. `Docts/TError.tex:141`: $[\![R_h(t_n)]\!]_\nu$ omits the factor $\nu$ on
   $\Delta t^2 \frac{\partial^2 \Psi_h}{\partial t^2}(t_n)$ (coinciding at $\nu = 1$); repaired in
   `abs_silf2StabilizedAvg_sub_taylor2_le` (`silf2StabilizedAvg_sq_ne_unscaled`).
-/

public section

namespace Papers.arxiv_2404_03603

open NumericalAnalysis Polynomial

/-! ### Part 1: Two-Parameter $(\delta, \mu)$ Linear $2$-Step Method -/

section MultistepFamily

/-- Scalar rescaling $(c\alpha, c\beta)$ of a $k$-step linear multistep method. -/
def scaleLinearMultistep {k : ℕ} (c : ℝ) (M : LinearMultistep k) : LinearMultistep k :=
  ⟨fun j ↦ c * M.alpha j, fun j ↦ c * M.beta j⟩
/-- Definitional unfolding of `scaleLinearMultistep`. -/
lemma scaleLinearMultistep_def {k : ℕ} (c : ℝ) (M : LinearMultistep k) :
    scaleLinearMultistep c M = ⟨fun j ↦ c * M.alpha j, fun j ↦ c * M.beta j⟩ := by rfl
/-- State-step coefficient `(scaleLinearMultistep c M).alpha j`. -/
@[simp, grind =] lemma scaleLinearMultistep_alpha {k : ℕ} (c : ℝ) (M : LinearMultistep k)
    (j : Fin (k + 1)) : (scaleLinearMultistep c M).alpha j = c * M.alpha j := by rfl
/-- Slope coefficient `(scaleLinearMultistep c M).beta j`. -/
@[simp, grind =] lemma scaleLinearMultistep_beta {k : ℕ} (c : ℝ) (M : LinearMultistep k)
    (j : Fin (k + 1)) : (scaleLinearMultistep c M).beta j = c * M.beta j := by rfl

/-- Two-parameter $(\delta, \mu)$ linear $2$-step method with $\alpha = (\delta - \frac{1}{2},
-2\delta, \delta + \frac{1}{2})$ and $\beta = (\mu, 1 - \delta - 2\mu, \delta + \mu)$. -/
noncomputable def deltaMuMultistep (δ μ : ℝ) : LinearMultistep 2 :=
  ⟨![δ - 1 / 2, -2 * δ, δ + 1 / 2], ![μ, 1 - δ - 2 * μ, δ + μ]⟩
/-- Definitional unfolding of `deltaMuMultistep`. -/
lemma deltaMuMultistep_def (δ μ : ℝ) : deltaMuMultistep δ μ =
    ⟨![δ - 1 / 2, -2 * δ, δ + 1 / 2], ![μ, 1 - δ - 2 * μ, δ + μ]⟩ := by rfl
/-- Coefficient $\alpha_0$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_alpha_zero (δ μ : ℝ) :
    (deltaMuMultistep δ μ).alpha 0 = δ - 1 / 2 := by rfl
/-- Coefficient $\alpha_1$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_alpha_one (δ μ : ℝ) :
    (deltaMuMultistep δ μ).alpha 1 = -2 * δ := by rfl
/-- Coefficient $\alpha_2$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_alpha_two (δ μ : ℝ) :
    (deltaMuMultistep δ μ).alpha 2 = δ + 1 / 2 := by rfl
/-- Coefficient $\beta_0$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_beta_zero (δ μ : ℝ) :
    (deltaMuMultistep δ μ).beta 0 = μ := by rfl
/-- Coefficient $\beta_1$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_beta_one (δ μ : ℝ) :
    (deltaMuMultistep δ μ).beta 1 = 1 - δ - 2 * μ := by rfl
/-- Coefficient $\beta_2$ of `deltaMuMultistep δ μ`. -/
@[simp, grind =] lemma deltaMuMultistep_beta_two (δ μ : ℝ) :
    (deltaMuMultistep δ μ).beta 2 = δ + μ := by rfl

/-- Scaling `deltaMuMultistep 1 0` by `2 / 3` recovers normalized `LinearMultistep.bdf2`. -/
theorem deltaMuMultistep_bdf2_eq :
    scaleLinearMultistep (2 / 3) (deltaMuMultistep 1 0) = LinearMultistep.bdf2 := by
  ext j
  · match j with
    | 0 => exact (by simp; norm_num : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).alpha 0 = 1 / 3)
    | 1 => exact (by simp; norm_num : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).alpha 1 = -4 / 3)
    | 2 => exact (by simp; norm_num : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).alpha 2 = 1)
  · match j with
    | 0 => exact (by simp : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).beta 0 = 0)
    | 1 => exact (by simp : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).beta 1 = 0)
    | 2 => exact (by simp : (2 / 3 : ℝ) * (deltaMuMultistep 1 0).beta 2 = 2 / 3)
/-- First generating polynomial identity linking `deltaMuMultistep 1 0` and `bdf2`. -/
theorem rhoPoly_deltaMuMultistep_bdf2 :
    C (2 / 3 : ℝ) * (deltaMuMultistep 1 0).rhoPoly = LinearMultistep.bdf2.rhoPoly := by
  rw [LinearMultistep.rhoPoly_def, LinearMultistep.rhoPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc, ← C_mul, ← scaleLinearMultistep_alpha, deltaMuMultistep_bdf2_eq]
/-- Second generating polynomial identity linking `deltaMuMultistep 1 0` and `bdf2`. -/
theorem sigmaPoly_deltaMuMultistep_bdf2 :
    C (2 / 3 : ℝ) * (deltaMuMultistep 1 0).sigmaPoly = LinearMultistep.bdf2.sigmaPoly := by
  rw [LinearMultistep.sigmaPoly_def, LinearMultistep.sigmaPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc, ← C_mul, ← scaleLinearMultistep_beta, deltaMuMultistep_bdf2_eq]

/-- Second-order semi-implicit backward differentiation formula (`SBDF2`, $\delta = 1, \mu = 1$). -/
noncomputable def sbdf2Multistep : LinearMultistep 2 := deltaMuMultistep 1 1
/-- Definitional unfolding of `sbdf2Multistep`. -/
lemma sbdf2Multistep_def : sbdf2Multistep = deltaMuMultistep 1 1 := by rfl
/-- State-step coefficient vector of `sbdf2Multistep`. -/
@[simp, grind =] lemma sbdf2Multistep_alpha : sbdf2Multistep.alpha = ![1 / 2, -2, 3 / 2] := by
  ext j; fin_cases j <;> norm_num [sbdf2Multistep_def, deltaMuMultistep_def]
/-- Slope coefficient vector of `sbdf2Multistep`. -/
@[simp, grind =] lemma sbdf2Multistep_beta : sbdf2Multistep.beta = ![1, -2, 2] := by
  ext j; fin_cases j <;> norm_num [sbdf2Multistep_def, deltaMuMultistep_def]

/-- Second-order Crank–Nicolson scheme (`CN2`, $\delta = 1 / 2, \mu = 0$) as a $2$-step method. -/
noncomputable def cn2Multistep : LinearMultistep 2 := deltaMuMultistep (1 / 2) 0
/-- Definitional unfolding of `cn2Multistep`. -/
lemma cn2Multistep_def : cn2Multistep = deltaMuMultistep (1 / 2) 0 := by rfl
/-- State-step coefficient vector of `cn2Multistep`. -/
@[simp, grind =] lemma cn2Multistep_alpha : cn2Multistep.alpha = ![0, -1, 1] := by
  ext j; fin_cases j <;> norm_num [cn2Multistep_def, deltaMuMultistep_def]
/-- Slope coefficient vector of `cn2Multistep`. -/
@[simp, grind =] lemma cn2Multistep_beta : cn2Multistep.beta = ![0, 1 / 2, 1 / 2] := by
  ext j; fin_cases j <;> norm_num [cn2Multistep_def, deltaMuMultistep_def]
/-- Exact equivalence between `cn2Multistep.multistepDefect` and `thetaWeight 0`. -/
theorem multistepDefect_cn2Multistep_eq_thetaWeight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y y' : ℝ → E) (t h : ℝ) :
    cn2Multistep.multistepDefect y y' t h = (y (t + 2 * h) - y (t + h)) -
        h • NumericalAnalysis.thetaWeight 0 (y' (t + h)) (y' (t + 2 * h)) := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_three, NumericalAnalysis.thetaWeight_zero,
    cn2Multistep_def]
  simp only [Fin.isValue, deltaMuMultistep_alpha_zero, deltaMuMultistep_beta_zero,
    deltaMuMultistep_alpha_one, deltaMuMultistep_beta_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_two, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_one,
    Nat.cast_one, one_mul, Fin.val_two, Nat.cast_ofNat]
  norm_num [smul_add, mul_smul]; abel

/-- Explicit centered Leapfrog $2$-step method ($\delta = 0, \mu = 0$). -/
noncomputable def leapfrogMultistep : LinearMultistep 2 := deltaMuMultistep 0 0
/-- Definitional unfolding of `leapfrogMultistep`. -/
lemma leapfrogMultistep_def : leapfrogMultistep = deltaMuMultistep 0 0 := by rfl
/-- State-step coefficient vector of `leapfrogMultistep`. -/
@[simp, grind =] lemma leapfrogMultistep_alpha :
    leapfrogMultistep.alpha = ![-1 / 2, 0, 1 / 2] := by
  ext j; fin_cases j <;> norm_num [leapfrogMultistep_def, deltaMuMultistep_def]
/-- Slope coefficient vector of `leapfrogMultistep`. -/
@[simp, grind =] lemma leapfrogMultistep_beta : leapfrogMultistep.beta = ![0, 1, 0] := by
  ext j; fin_cases j <;> norm_num [leapfrogMultistep_def, deltaMuMultistep_def]

/-- Zeroth algebraic error constant $C_0(\delta, \mu) = 0$ for all $\delta, \mu \in \mathbb{R}$. -/
@[grind =] theorem errorConstant_zero_deltaMuMultistep (δ μ : ℝ) :
    (deltaMuMultistep δ μ).errorConstant 0 = 0 := by
  rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_three]; simp; ring
/-- First algebraic error constant $C_1(\delta, \mu) = 0$ for all $\delta, \mu \in \mathbb{R}$. -/
@[grind =] theorem errorConstant_one_deltaMuMultistep (δ μ : ℝ) :
    (deltaMuMultistep δ μ).errorConstant 1 = 0 := by
  rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_three]; simp [Nat.factorial]; ring
/-- Second algebraic error constant $C_2(\delta, \mu) = 0$ for all $\delta, \mu \in \mathbb{R}$. -/
@[grind =] theorem errorConstant_two_deltaMuMultistep (δ μ : ℝ) :
    (deltaMuMultistep δ μ).errorConstant 2 = 0 := by
  rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_three]; simp [Nat.factorial]; ring
/-- Third algebraic error constant $C_3(\delta, \mu) = \frac{1}{6} - \frac{\delta}{2} - \mu$. -/
theorem errorConstant_three_deltaMuMultistep (δ μ : ℝ) :
    (deltaMuMultistep δ μ).errorConstant 3 = 1 / 6 - δ / 2 - μ := by
  rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_three]; simp [Nat.factorial]; ring
/-- Every member of `deltaMuMultistep δ μ` is consistent of order $2$ for all $\delta, \mu$. -/
theorem isConsistentOfOrder_two_deltaMuMultistep (δ μ : ℝ) :
    (deltaMuMultistep δ μ).IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]; intro q hq; interval_cases q
  · exact errorConstant_zero_deltaMuMultistep δ μ
  · exact errorConstant_one_deltaMuMultistep δ μ
  · exact errorConstant_two_deltaMuMultistep δ μ

/-- Normalized $(\delta, \mu) = (1, 0)$ ($\mathrm{BDF}2$) is zero-stable. -/
theorem isZeroStable_deltaMu_bdf2 :
    (scaleLinearMultistep (2 / 3) (deltaMuMultistep 1 0)).IsZeroStable := by
  rw [deltaMuMultistep_bdf2_eq]; exact LinearMultistep.isZeroStable_bdf2
/-- The $(\delta, \mu) = (1, 0)$ ($\mathrm{BDF}2$) scheme is multistep $A$-stable. -/
theorem isMultistepAStable_deltaMu_bdf2 : (deltaMuMultistep 1 0).IsMultistepAStable := by
  rw [LinearMultistep.isMultistepAStable_iff]; intro q hq
  have hbdf :=
    LinearMultistep.isMultistepAStable_iff.mp LinearMultistep.isMultistepAStable_bdf2 q hq
  refine ⟨?_, fun ζ hζ ↦ hbdf.2 ζ ?_⟩
  · intro h0; have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast, deltaMuMultistep_alpha_two, deltaMuMultistep_beta_two, add_zero] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at hre; linarith
  · rw [LinearMultistep.eval_stabilityPoly, ← rhoPoly_deltaMuMultistep_bdf2,
      ← sigmaPoly_deltaMuMultistep_bdf2, map_mul, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    rw [LinearMultistep.eval_stabilityPoly] at hζ; linear_combination ((2 / 3 : ℝ) : ℂ) * hζ

/-- Banach-space $O(\Delta t^3)$ multistep defect bound for `deltaMuMultistep δ μ`. -/
theorem norm_multistepDefect_deltaMuMultistep_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (δ μ : ℝ) {y : ℝ → E} (hy : ContDiff ℝ (3 : ℕ) y) {t dt M₃ : ℝ} (hdt : 0 ≤ dt)
    (hM₃ : ∀ s ∈ Set.Icc t (t + 2 * dt), ‖iteratedDeriv 3 y s‖ ≤ M₃) :
    ‖(deltaMuMultistep δ μ).multistepDefect y (deriv y) t dt‖ ≤
      (|δ| / 3 + |1 - δ - 2 * μ| / 2 + (4 / 3) * |δ + 1 / 2| + 2 * |δ + μ|) * M₃ * dt ^ 3 := by
  refine (LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder (deltaMuMultistep δ μ)
    (by decide : 1 ≤ 2) (isConsistentOfOrder_two_deltaMuMultistep δ μ) hy hdt
    (by simpa using hM₃)).trans_eq ?_
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat, deltaMuMultistep_alpha_zero, deltaMuMultistep_beta_zero,
    deltaMuMultistep_alpha_one, deltaMuMultistep_beta_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_two, Nat.factorial]
  rw [show |-2 * δ| = 2 * |δ| by rw [abs_mul]; norm_num]; norm_num; ring

end MultistepFamily

/-! ### Part 2: Centered-$t_{n+\delta}$ Appendix A Taylor Analysis -/

section CenteredTaylor

private noncomputable def taylorRemIcc (f : ℝ → ℝ) (a b x₀ x : ℝ) (n : ℕ) (ξ : ℝ) : Prop :=
  f x = (∑ k ∈ Finset.range (n + 1),
      ((x - x₀) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k f (Set.Icc a b) x₀) +
    ((x - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) * iteratedDeriv (n + 1) f ξ

private lemma taylor_lagrange_Ioc {f : ℝ → ℝ} {a b : ℝ} (x₀ x : ℝ) (n : ℕ)
    (hx₀ : x₀ ∈ Set.Ioc a b) (hx : x ∈ Set.Icc a b)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Ioo a b, taylorRemIcc f a b x₀ x n ξ := by
  have hab : a < b := hx₀.1.trans_le hx₀.2
  rcases eq_or_ne x₀ x with rfl | hne
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [taylorRemIcc, Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
  · have hsub : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc ⟨hx₀.1.le, hx₀.2⟩ hx
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne (hf.mono hsub)
    rw [Set.uIoo] at hξ
    have hpoly : taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = ∑ k ∈ Finset.range (n + 1),
        ((x - x₀) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k f (Set.Icc a b) x₀ := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)
      have hderiv : iteratedDerivWithin k f (Set.uIcc x₀ x) x₀ =
          iteratedDerivWithin k f (Set.Icc a b) x₀ := by
        rcases hx₀.2.eq_or_lt with rfl | hlt
        · have hxlt : x < x₀ := lt_of_le_of_ne hx.2 hne.symm
          have hc : Set.Icc x x₀ =ᶠ[nhds x₀] Set.Icc a x₀ := by
            filter_upwards [Ioi_mem_nhds hxlt] with y hy
            exact ⟨fun h ↦ ⟨hx.1.trans h.1, h.2⟩, fun h ↦ ⟨le_of_lt hy, h.2⟩⟩
          rw [Set.uIcc_of_ge hxlt.le, iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hc]
        · have hca : ContDiffAt ℝ k f x₀ :=
            (hf.contDiffAt (Icc_mem_nhds hx₀.1 hlt)).of_le (by exact_mod_cast hkn)
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hca Set.left_mem_uIcc,
            iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hca ⟨hx₀.1.le, hx₀.2⟩]
      rw [hderiv, smul_eq_mul, div_eq_inv_mul]
    rw [hpoly] at hlag
    exact ⟨ξ, ⟨lt_of_le_of_lt (le_min hx₀.1.le hx.1) hξ.1, lt_of_lt_of_le hξ.2 (max_le hx₀.2 hx.2)⟩,
      by rw [taylorRemIcc]; linear_combination hlag⟩

private lemma abs_mul_three_comb_le {c a₁ a₂ a₃ r₁ r₂ r₃ M : ℝ} (hc : 0 ≤ c)
    (hr₁ : |r₁| ≤ M) (hr₂ : |r₂| ≤ M) (hr₃ : |r₃| ≤ M) :
    |c * (a₁ * r₁ + a₂ * r₂ + a₃ * r₃)| ≤ c * (|a₁| + |a₂| + |a₃|) * M := by
  have hsum : |a₁ * r₁ + a₂ * r₂ + a₃ * r₃| ≤ (|a₁| + |a₂| + |a₃|) * M :=
    calc |a₁ * r₁ + a₂ * r₂ + a₃ * r₃|
        ≤ |a₁ * r₁ + a₂ * r₂| + |a₃ * r₃| := abs_add_le _ _
      _ ≤ |a₁ * r₁| + |a₂ * r₂| + |a₃ * r₃| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a₁| * |r₁| + |a₂| * |r₂| + |a₃| * |r₃| := by simp only [abs_mul]
      _ ≤ |a₁| * M + |a₂| * M + |a₃| * M := by gcongr
      _ = (|a₁| + |a₂| + |a₃|) * M := by ring
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hc

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (k : ℕ)
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    rw [← differentiableWithinAt_univ, ← iteratedDerivWithin_univ]
    exact hf.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self k)
      (by rw [Set.insert_eq_of_mem (Set.mem_univ x)]; exact uniqueDiffOn_univ)
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

private lemma iteratedDeriv_two_comp {F φ : ℝ → ℝ} {x : ℝ}
    (hF : ContDiff ℝ (2 : ℕ) F) (hφ : ContDiffAt ℝ (2 : ℕ) φ x) :
    iteratedDeriv 2 (F ∘ φ) x =
      deriv F (φ x) * iteratedDeriv 2 φ x + iteratedDeriv 2 F (φ x) * deriv φ x ^ 2 := by
  have hd1_ev : deriv (F ∘ φ) =ᶠ[nhds x] fun s ↦ deriv F (φ s) * deriv φ s := by
    filter_upwards [hφ.eventually (by simp)] with s hs
    exact deriv_comp s (hF.differentiable (by decide) (φ s)) (hs.differentiableAt (by decide))
  have hd_φ : HasDerivAt φ (deriv φ x) x := (hφ.differentiableAt (by decide)).hasDerivAt
  have hd_F' : HasDerivAt (fun s ↦ deriv F (φ s)) (iteratedDeriv 2 F (φ x) * deriv φ x) x := by
    simpa [Function.comp_def] using (hasDerivAt_iteratedDeriv 1 hF.contDiffAt).comp x hd_φ
  have hd_φ' : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
    simpa using hasDerivAt_iteratedDeriv 1 hφ
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq,
    show deriv (fun s ↦ deriv F (φ s) * deriv φ s) x = _ from (hd_F'.fun_mul hd_φ').deriv]; ring

private lemma iteratedDeriv_three_comp {F φ : ℝ → ℝ} {x : ℝ}
    (hF : ContDiff ℝ (3 : ℕ) F) (hφ : ContDiffAt ℝ (3 : ℕ) φ x) :
    iteratedDeriv 3 (F ∘ φ) x = deriv F (φ x) * iteratedDeriv 3 φ x +
        3 * iteratedDeriv 2 F (φ x) * deriv φ x * iteratedDeriv 2 φ x +
        iteratedDeriv 3 F (φ x) * deriv φ x ^ 3 := by
  have hd2_ev : iteratedDeriv 2 (F ∘ φ) =ᶠ[nhds x] fun s ↦
      deriv F (φ s) * iteratedDeriv 2 φ s + iteratedDeriv 2 F (φ s) * deriv φ s ^ 2 := by
    filter_upwards [hφ.eventually (by simp)] with s hs
    exact iteratedDeriv_two_comp (hF.of_le (by decide)) (hs.of_le (by decide))
  have hd_φ : HasDerivAt φ (deriv φ x) x := (hφ.differentiableAt (by decide)).hasDerivAt
  have hd_φ1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
    simpa using hasDerivAt_iteratedDeriv 1 (hφ.of_le (by decide))
  have hd_φ2 := hasDerivAt_iteratedDeriv 2 hφ
  have hd_F1 : HasDerivAt (fun s ↦ deriv F (φ s)) (iteratedDeriv 2 F (φ x) * deriv φ x) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_iteratedDeriv 1 (hF.of_le (by decide)).contDiffAt).comp x hd_φ
  have hd_F2 : HasDerivAt (fun s ↦ iteratedDeriv 2 F (φ s))
      (iteratedDeriv 3 F (φ x) * deriv φ x) x := by
    simpa [Function.comp_def] using (hasDerivAt_iteratedDeriv 2 hF.contDiffAt).comp x hd_φ
  rw [iteratedDeriv_succ (n := 2), hd2_ev.deriv_eq,
    show deriv (fun s ↦
      deriv F (φ s) * iteratedDeriv 2 φ s + iteratedDeriv 2 F (φ s) * deriv φ s ^ 2) x = _ from
      ((hd_F1.fun_mul hd_φ2).fun_add (hd_F2.fun_mul (hd_φ1.fun_pow 2))).deriv]
  simp only [Nat.cast_ofNat]; ring

/-- Divided-difference operator $\frac{(\delta + 1/2)\varphi(t + \Delta t) - 2\delta\varphi(t) +
(\delta - 1/2)\varphi(t - \Delta t)}{\Delta t}$ centered about $t_{n+\delta}$. -/
noncomputable def centeredTimeDiff (φ : ℝ → ℝ) (t dt δ : ℝ) : ℝ :=
  ((δ + 1 / 2) * φ (t + dt) - 2 * δ * φ t + (δ - 1 / 2) * φ (t - dt)) / dt
/-- Definitional unfolding of `centeredTimeDiff`. -/
lemma centeredTimeDiff_def (φ : ℝ → ℝ) (t dt δ : ℝ) : centeredTimeDiff φ t dt δ =
    ((δ + 1 / 2) * φ (t + dt) - 2 * δ * φ t + (δ - 1 / 2) * φ (t - dt)) / dt := by rfl
/-- Evaluation rule for `centeredTimeDiff`. -/
@[simp, grind =] lemma centeredTimeDiff_apply (φ : ℝ → ℝ) (t dt δ : ℝ) : centeredTimeDiff φ t dt δ =
    ((δ + 1 / 2) * φ (t + dt) - 2 * δ * φ t + (δ - 1 / 2) * φ (t - dt)) / dt := by rfl

/-- Three-level right-hand side combination $(\delta + \mu)F(\varphi(t + \Delta t)) +
(1 - \delta - 2\mu)F(\varphi(t)) + \mu F(\varphi(t - \Delta t))$ centered about $t_{n+\delta}$. -/
noncomputable def centeredRHSCombo (F : ℝ → ℝ) (φ : ℝ → ℝ) (t dt δ μ : ℝ) : ℝ :=
  (δ + μ) * F (φ (t + dt)) + (1 - δ - 2 * μ) * F (φ t) + μ * F (φ (t - dt))
/-- Definitional unfolding of `centeredRHSCombo`. -/
lemma centeredRHSCombo_def (F : ℝ → ℝ) (φ : ℝ → ℝ) (t dt δ μ : ℝ) : centeredRHSCombo F φ t dt δ μ =
    (δ + μ) * F (φ (t + dt)) + (1 - δ - 2 * μ) * F (φ t) + μ * F (φ (t - dt)) := by rfl
/-- Evaluation rule for `centeredRHSCombo`. -/
@[simp, grind =] lemma centeredRHSCombo_apply (F : ℝ → ℝ) (φ : ℝ → ℝ) (t dt δ μ : ℝ) :
    centeredRHSCombo F φ t dt δ μ =
      (δ + μ) * F (φ (t + dt)) + (1 - δ - 2 * μ) * F (φ t) + μ * F (φ (t - dt)) := by rfl

/-- At $(\delta, \mu) = (1 / 2, 0)$ (`CN2`), `centeredRHSCombo` coincides with `thetaWeight 0`. -/
theorem centeredRHSCombo_crankNicolson (F φ : ℝ → ℝ) (t dt : ℝ) :
    centeredRHSCombo F φ t dt (1 / 2) 0 =
      NumericalAnalysis.thetaWeight 0 (F (φ t)) (F (φ (t + dt))) := by
  rw [centeredRHSCombo_def, NumericalAnalysis.thetaWeight_zero, smul_eq_mul]; ring

/-- Raw third-derivative Taylor coefficient $(1 - \delta)^3(\delta + \frac{1}{2}) + 2\delta^4 -
(1 + \delta)^3(\delta - \frac{1}{2})$ of the $t_{n+\delta}$-centered difference operator. -/
noncomputable def deltaMuCenteredThirdCoeff (δ : ℝ) : ℝ :=
  (1 - δ) ^ 3 * (δ + 1 / 2) + 2 * δ ^ 4 - (1 + δ) ^ 3 * (δ - 1 / 2)
/-- Definitional unfolding of `deltaMuCenteredThirdCoeff`. -/
lemma deltaMuCenteredThirdCoeff_def (δ : ℝ) : deltaMuCenteredThirdCoeff δ =
    (1 - δ) ^ 3 * (δ + 1 / 2) + 2 * δ ^ 4 - (1 + δ) ^ 3 * (δ - 1 / 2) := by rfl
/-- Exact polynomial simplification `deltaMuCenteredThirdCoeff δ = 1 - 3 * δ ^ 2`. -/
theorem deltaMuCenteredThirdCoeff_eq (δ : ℝ) : deltaMuCenteredThirdCoeff δ = 1 - 3 * δ ^ 2 := by
  rw [deltaMuCenteredThirdCoeff_def]; ring

/-- Exact bridge between the scalar centered residual and `(deltaMuMultistep δ μ).multistepDefect`
at base time `t - dt` and step size `dt ≠ 0`. -/
theorem centeredTimeDiff_mul_eq_multistepDefect (F φ : ℝ → ℝ) (t : ℝ) {dt : ℝ}
    (hdt : dt ≠ 0) (δ μ : ℝ) :
    (centeredTimeDiff φ t dt δ - centeredRHSCombo F φ t dt δ μ) * dt =
      (deltaMuMultistep δ μ).multistepDefect φ (fun s ↦ F (φ s)) (t - dt) dt := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_three, centeredTimeDiff_def,
    centeredRHSCombo_def]
  simp only [Fin.isValue, deltaMuMultistep_alpha_zero, deltaMuMultistep_beta_zero,
    deltaMuMultistep_alpha_one, deltaMuMultistep_beta_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_two, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_one,
    Nat.cast_one, one_mul, sub_add_cancel, Fin.val_two, Nat.cast_ofNat, smul_eq_mul,
    show t - dt + 2 * dt = t + dt by ring]
  field_simp [hdt]; ring

/-- Second-order $O(\Delta t^2)$ truncation bound for `centeredTimeDiff` relative to
`deriv φ (t + δ * dt)` on $[t - \Delta t, t + \Delta t]$ for $\delta \in [0, 1]$. -/
theorem abs_centeredTimeDiff_sub_deriv_le {φ : ℝ → ℝ} {t dt δ M₃ : ℝ} (hdt : 0 < dt)
    (hδ : δ ∈ Set.Icc 0 1) (hφ : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hd : DifferentiableAt ℝ φ (t + δ * dt))
    (hM₃ : ∀ s ∈ Set.Icc (t - dt) (t + dt), |iteratedDeriv 3 φ s| ≤ M₃) :
    |centeredTimeDiff φ t dt δ - deriv φ (t + δ * dt)| ≤
      ((|δ + 1 / 2| * (1 - δ) ^ 3 + 2 * δ ^ 4 + |δ - 1 / 2| * (1 + δ) ^ 3) / 6) * M₃ * dt ^ 2 := by
  have htδ : t + δ * dt ∈ Set.Ioc (t - dt) (t + dt) := ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_lagrange_Ioc (t + δ * dt) (t + dt) 2 htδ ⟨by linarith, le_rfl⟩ hφ
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_lagrange_Ioc (t + δ * dt) t 2 htδ ⟨by linarith, by linarith⟩ hφ
  obtain ⟨ξ₃, hξ₃, h3⟩ := taylor_lagrange_Ioc (t + δ * dt) (t - dt) 2 htδ ⟨le_rfl, by linarith⟩ hφ
  rw [taylorRemIcc] at h1 h2 h3
  have hd1 : derivWithin φ (Set.Icc (t - dt) (t + dt)) (t + δ * dt) = deriv φ (t + δ * dt) :=
    hd.derivWithin (uniqueDiffOn_Icc (by linarith) _ ⟨htδ.1.le, htδ.2⟩)
  have hcomb : centeredTimeDiff φ t dt δ - deriv φ (t + δ * dt) =
      (dt ^ 2 / 6) * (((δ + 1 / 2) * (1 - δ) ^ 3) * iteratedDeriv 3 φ ξ₁ +
        (2 * δ ^ 4) * iteratedDeriv 3 φ ξ₂ +
        (-(δ - 1 / 2) * (1 + δ) ^ 3) * iteratedDeriv 3 φ ξ₃) := by
    rw [centeredTimeDiff_def, ← hd1, h1, h2, h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      iteratedDerivWithin_zero, iteratedDerivWithin_one]; norm_num; field_simp [hdt.ne']; ring
  rw [hcomb]
  refine (abs_mul_three_comb_le (by positivity) (hM₃ ξ₁ (Set.Ioo_subset_Icc_self hξ₁))
    (hM₃ ξ₂ (Set.Ioo_subset_Icc_self hξ₂)) (hM₃ ξ₃ (Set.Ioo_subset_Icc_self hξ₃))).trans_eq ?_
  rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hδ.2),
    abs_of_nonneg (by positivity : 0 ≤ 2 * δ ^ 4), neg_mul, abs_neg, abs_mul, abs_pow,
    abs_of_nonneg (by linarith [hδ.1] : 0 ≤ 1 + δ)]; ring

/-- Explicit third-order Taylor expansion of `centeredTimeDiff` around $t_{n+\delta}$ with leading
term $\frac{\Delta t^2}{6}(1 - 3\delta^2)\varphi'''(t_{n+\delta})$ and $O(\Delta t^3)$ remainder. -/
theorem abs_centeredTimeDiff_sub_taylor3_le {φ : ℝ → ℝ} {t dt δ M₄ : ℝ} (hdt : 0 < dt)
    (hδ : δ ∈ Set.Icc 0 1) (hφ : ContDiffOn ℝ (4 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hd : ContDiffAt ℝ (3 : ℕ) φ (t + δ * dt))
    (hM₄ : ∀ s ∈ Set.Icc (t - dt) (t + dt), |iteratedDeriv 4 φ s| ≤ M₄) :
    |centeredTimeDiff φ t dt δ - (deriv φ (t + δ * dt) +
        (dt ^ 2 / 6) * (1 - 3 * δ ^ 2) * iteratedDeriv 3 φ (t + δ * dt))| ≤
      ((|δ + 1 / 2| * (1 - δ) ^ 4 + 2 * δ ^ 5 + |δ - 1 / 2| * (1 + δ) ^ 4) / 24) * M₄ * dt ^ 3 := by
  have htδ : t + δ * dt ∈ Set.Ioc (t - dt) (t + dt) := ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_lagrange_Ioc (t + δ * dt) (t + dt) 3 htδ ⟨by linarith, le_rfl⟩ hφ
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_lagrange_Ioc (t + δ * dt) t 3 htδ ⟨by linarith, by linarith⟩ hφ
  obtain ⟨ξ₃, hξ₃, h3⟩ := taylor_lagrange_Ioc (t + δ * dt) (t - dt) 3 htδ ⟨le_rfl, by linarith⟩ hφ
  rw [taylorRemIcc] at h1 h2 h3
  have hu := uniqueDiffOn_Icc (a := t - dt) (b := t + dt) (by linarith)
  have hd1 : derivWithin φ (Set.Icc (t - dt) (t + dt)) (t + δ * dt) = deriv φ (t + δ * dt) :=
    (hd.differentiableAt (by decide)).derivWithin (hu _ ⟨htδ.1.le, htδ.2⟩)
  have hd3 : iteratedDerivWithin 3 φ (Set.Icc (t - dt) (t + dt)) (t + δ * dt) =
      iteratedDeriv 3 φ (t + δ * dt) := iteratedDerivWithin_eq_iteratedDeriv hu hd ⟨htδ.1.le, htδ.2⟩
  have hcomb : centeredTimeDiff φ t dt δ - (deriv φ (t + δ * dt) +
        (dt ^ 2 / 6) * (1 - 3 * δ ^ 2) * iteratedDeriv 3 φ (t + δ * dt)) =
      (dt ^ 3 / 24) * (((δ + 1 / 2) * (1 - δ) ^ 4) * iteratedDeriv 4 φ ξ₁ +
        (-2 * δ ^ 5) * iteratedDeriv 4 φ ξ₂ +
        ((δ - 1 / 2) * (1 + δ) ^ 4) * iteratedDeriv 4 φ ξ₃) := by
    rw [centeredTimeDiff_def, ← hd1, ← hd3, h1, h2, h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      iteratedDerivWithin_zero, iteratedDerivWithin_one]; norm_num; field_simp [hdt.ne']; ring
  rw [hcomb]
  refine (abs_mul_three_comb_le (by positivity) (hM₄ ξ₁ (Set.Ioo_subset_Icc_self hξ₁))
    (hM₄ ξ₂ (Set.Ioo_subset_Icc_self hξ₂)) (hM₄ ξ₃ (Set.Ioo_subset_Icc_self hξ₃))).trans_eq ?_
  have hδ0 : 0 ≤ δ := hδ.1
  rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hδ.2), neg_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * δ ^ 5), abs_mul, abs_pow,
    abs_of_nonneg (by linarith [hδ.1] : 0 ≤ 1 + δ)]; ring

/-- Partition-of-unity identity $(\delta + \mu) + (1 - \delta - 2\mu) + \mu = 1$. -/
theorem centeredWeightSum_eq_one (δ μ : ℝ) : (δ + μ) + (1 - δ - 2 * μ) + μ = 1 := by ring
/-- Vanishing $t_{n+\delta}$-centered first moment of the right-hand side weights. -/
theorem centeredLinearMoment_eq_zero (δ μ : ℝ) :
    (δ + μ) * (1 - δ) + (1 - δ - 2 * μ) * (-δ) + μ * (-1 - δ) = 0 := by ring
/-- Quadratic moment identity for the $t_{n+\delta}$-centered right-hand side weights. -/
theorem centeredQuadMoment_eq (δ μ : ℝ) :
    (δ + μ) * (1 - δ) ^ 2 / 2 + (1 - δ - 2 * μ) * δ ^ 2 / 2 + μ * (1 + δ) ^ 2 / 2 =
      (2 * μ + δ - δ ^ 2) / 2 := by ring

private lemma abs_centeredCombo_id_sub_eval_le {g : ℝ → ℝ} {t dt δ μ B₂ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (hdt : 0 ≤ dt) (hg : ContDiffOn ℝ (2 : ℕ) g (Set.Icc (t - dt) (t + dt)))
    (hB₂ : ∀ ξ ∈ Set.Ioo (t - dt) (t + dt), |iteratedDeriv 2 g ξ| ≤ B₂) :
    |centeredRHSCombo id g t dt δ μ - g (t + δ * dt)| ≤
      ((|δ + μ| * (1 - δ) ^ 2 + |1 - δ - 2 * μ| * δ ^ 2 + |μ| * (1 + δ) ^ 2) / 2) *
        B₂ * dt ^ 2 := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · have h0 : centeredRHSCombo id g t 0 δ μ - g (t + δ * 0) = 0 := by simp; ring
    rw [h0]; simp
  have htδ : t + δ * dt ∈ Set.Ioc (t - dt) (t + dt) := ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_lagrange_Ioc (t + δ * dt) (t + dt) 1 htδ ⟨by linarith, le_rfl⟩ hg
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_lagrange_Ioc (t + δ * dt) t 1 htδ ⟨by linarith, by linarith⟩ hg
  obtain ⟨ξ₃, hξ₃, h3⟩ := taylor_lagrange_Ioc (t + δ * dt) (t - dt) 1 htδ ⟨le_rfl, by linarith⟩ hg
  rw [taylorRemIcc] at h1 h2 h3
  have hcomb : centeredRHSCombo id g t dt δ μ - g (t + δ * dt) =
      (dt ^ 2 / 2) * (((δ + μ) * (1 - δ) ^ 2) * iteratedDeriv 2 g ξ₁ +
        ((1 - δ - 2 * μ) * δ ^ 2) * iteratedDeriv 2 g ξ₂ +
        (μ * (1 + δ) ^ 2) * iteratedDeriv 2 g ξ₃) := by
    rw [centeredRHSCombo_def, id, id, id, h1, h2, h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      iteratedDerivWithin_zero]; norm_num; ring
  rw [hcomb]
  refine (abs_mul_three_comb_le (by positivity) (hB₂ ξ₁ hξ₁) (hB₂ ξ₂ hξ₂)
    (hB₂ ξ₃ hξ₃)).trans_eq ?_
  simp only [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hδ.2), abs_of_nonneg hδ.1,
    abs_of_nonneg (by linarith [hδ.1] : 0 ≤ 1 + δ)]; ring

private lemma abs_centeredCombo_id_sub_taylor2_le {g : ℝ → ℝ} {t dt δ μ D₂ B₃ : ℝ}
    (hδ : δ ∈ Set.Icc 0 1) (hdt : 0 ≤ dt) (hg : ContDiffOn ℝ (3 : ℕ) g (Set.Icc (t - dt) (t + dt)))
    (hD₂ : 0 < dt → iteratedDerivWithin 2 g (Set.Icc (t - dt) (t + dt)) (t + δ * dt) = D₂)
    (hB₃ : ∀ ξ ∈ Set.Ioo (t - dt) (t + dt), |iteratedDeriv 3 g ξ| ≤ B₃) :
    |centeredRHSCombo id g t dt δ μ -
        (g (t + δ * dt) + dt ^ 2 * ((2 * μ + δ - δ ^ 2) / 2) * D₂)| ≤
      ((|δ + μ| * (1 - δ) ^ 3 + |1 - δ - 2 * μ| * δ ^ 3 + |μ| * (1 + δ) ^ 3) / 6) *
        B₃ * dt ^ 3 := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · have h0 : centeredRHSCombo id g t 0 δ μ -
        (g (t + δ * 0) + 0 ^ 2 * ((2 * μ + δ - δ ^ 2) / 2) * D₂) = 0 := by simp; ring
    rw [h0]; simp
  have htδ : t + δ * dt ∈ Set.Ioc (t - dt) (t + dt) := ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_lagrange_Ioc (t + δ * dt) (t + dt) 2 htδ ⟨by linarith, le_rfl⟩ hg
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_lagrange_Ioc (t + δ * dt) t 2 htδ ⟨by linarith, by linarith⟩ hg
  obtain ⟨ξ₃, hξ₃, h3⟩ := taylor_lagrange_Ioc (t + δ * dt) (t - dt) 2 htδ ⟨le_rfl, by linarith⟩ hg
  rw [taylorRemIcc] at h1 h2 h3
  have hcomb : centeredRHSCombo id g t dt δ μ -
        (g (t + δ * dt) + dt ^ 2 * ((2 * μ + δ - δ ^ 2) / 2) * D₂) =
      (dt ^ 3 / 6) * (((δ + μ) * (1 - δ) ^ 3) * iteratedDeriv 3 g ξ₁ +
        (-(1 - δ - 2 * μ) * δ ^ 3) * iteratedDeriv 3 g ξ₂ +
        (-μ * (1 + δ) ^ 3) * iteratedDeriv 3 g ξ₃) := by
    rw [centeredRHSCombo_def, id, id, id, h1, h2, h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      iteratedDerivWithin_zero, hD₂ hdt_pos]; norm_num; ring
  rw [hcomb]
  refine (abs_mul_three_comb_le (by positivity) (hB₃ ξ₁ hξ₁) (hB₃ ξ₂ hξ₂)
    (hB₃ ξ₃ hξ₃)).trans_eq ?_
  simp only [neg_mul, abs_neg, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hδ.2),
    abs_of_nonneg hδ.1, abs_of_nonneg (by linarith [hδ.1] : 0 ≤ 1 + δ)]; ring

/-- Second-order $O(\Delta t^2)$ consistency bound for `centeredRHSCombo F φ t dt δ μ` around
$F(\varphi(t + \delta\Delta t))$ for all $\delta \in [0, 1]$, $\mu \in \mathbb{R}$,
$\Delta t \ge 0$. -/
theorem abs_centeredRHSCombo_sub_eval_le {F φ : ℝ → ℝ} {t dt δ μ M₁ M₂ K₁ K₂ : ℝ}
    (hδ : δ ∈ Set.Icc 0 1) (hdt : 0 ≤ dt) (hφ : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hM : ∀ s ∈ Set.Icc (t - dt) (t + dt), |deriv φ s| ≤ M₁ ∧ |iteratedDeriv 2 φ s| ≤ M₂)
    (hF : ContDiff ℝ (2 : ℕ) F)
    (hK : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      |deriv F (φ s)| ≤ K₁ ∧ |iteratedDeriv 2 F (φ s)| ≤ K₂) :
    |centeredRHSCombo F φ t dt δ μ - F (φ (t + δ * dt))| ≤
      ((|δ + μ| * (1 - δ) ^ 2 + |1 - δ - 2 * μ| * δ ^ 2 + |μ| * (1 + δ) ^ 2) / 2) *
        (K₁ * M₂ + K₂ * M₁ ^ 2) * dt ^ 2 := by
  refine abs_centeredCombo_id_sub_eval_le (g := F ∘ φ) hδ hdt (hF.comp_contDiffOn hφ) fun ξ hξ ↦ ?_
  obtain ⟨hM1, hM2⟩ := hM ξ (Set.Ioo_subset_Icc_self hξ)
  obtain ⟨hK1, hK2⟩ := hK ξ (Set.Ioo_subset_Icc_self hξ)
  rw [iteratedDeriv_two_comp hF (hφ.contDiffAt (Icc_mem_nhds hξ.1 hξ.2))]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow]
  exact add_le_add (mul_le_mul hK1 hM2 (abs_nonneg _) ((abs_nonneg _).trans hK1))
    (mul_le_mul hK2 (pow_le_pow_left₀ (abs_nonneg _) hM1 2) (by positivity)
      ((abs_nonneg _).trans hK2))

/-- Third-order Taylor expansion of `centeredRHSCombo F φ t dt δ μ` around $t_{n+\delta}$ with exact
composite quadratic coefficient $\Delta t^2 \frac{2\mu + \delta - \delta^2}{2}\bigl(F'(\varphi)
\varphi'' + F''(\varphi)(\varphi')^2\bigr)(t_{n+\delta})$ and $O(\Delta t^3)$ remainder. -/
theorem abs_centeredRHSCombo_sub_taylor2_le {F φ : ℝ → ℝ} {t dt δ μ M₁ M₂ M₃ K₁ K₂ K₃ : ℝ}
    (hδ : δ ∈ Set.Icc 0 1) (hdt : 0 ≤ dt) (hφ : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hd : ContDiffAt ℝ (2 : ℕ) φ (t + δ * dt))
    (hM : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      |deriv φ s| ≤ M₁ ∧ |iteratedDeriv 2 φ s| ≤ M₂ ∧ |iteratedDeriv 3 φ s| ≤ M₃)
    (hF : ContDiff ℝ (3 : ℕ) F)
    (hK : ∀ s ∈ Set.Icc (t - dt) (t + dt), |deriv F (φ s)| ≤ K₁ ∧
      |iteratedDeriv 2 F (φ s)| ≤ K₂ ∧ |iteratedDeriv 3 F (φ s)| ≤ K₃) :
    |centeredRHSCombo F φ t dt δ μ - (F (φ (t + δ * dt)) + dt ^ 2 * ((2 * μ + δ - δ ^ 2) / 2) *
        (deriv F (φ (t + δ * dt)) * iteratedDeriv 2 φ (t + δ * dt) +
          iteratedDeriv 2 F (φ (t + δ * dt)) * deriv φ (t + δ * dt) ^ 2))| ≤
      ((|δ + μ| * (1 - δ) ^ 3 + |1 - δ - 2 * μ| * δ ^ 3 + |μ| * (1 + δ) ^ 3) / 6) *
        (K₁ * M₃ + 3 * K₂ * M₁ * M₂ + K₃ * M₁ ^ 3) * dt ^ 3 := by
  refine abs_centeredCombo_id_sub_taylor2_le (g := F ∘ φ) hδ hdt (hF.comp_contDiffOn hφ)
    (fun _ ↦ ?_) fun ξ hξ ↦ ?_
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      ((hF.of_le (by decide)).contDiffAt.comp _ hd) ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩]
    exact iteratedDeriv_two_comp (hF.of_le (by decide)) hd
  · obtain ⟨hM1, hM2, hM3⟩ := hM ξ (Set.Ioo_subset_Icc_self hξ)
    obtain ⟨hK1, hK2, hK3⟩ := hK ξ (Set.Ioo_subset_Icc_self hξ)
    rw [iteratedDeriv_three_comp hF (hφ.contDiffAt (Icc_mem_nhds hξ.1 hξ.2))]
    have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans hM1
    have hK₁_nn : 0 ≤ K₁ := (abs_nonneg _).trans hK1
    have hK₂_nn : 0 ≤ K₂ := (abs_nonneg _).trans hK2
    have hK₃_nn : 0 ≤ K₃ := (abs_nonneg _).trans hK3
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]; gcongr

/-- Concrete witness for the first Appendix A typographical discrepancy along $\varphi \equiv 0$,
$F(u) = u$, $(\delta, \mu) = (1, 1)$, and $\Delta t \ne 0$. -/
theorem centeredRHSCombo_const_ne_unweighted_deriv_sum (t : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    centeredRHSCombo (fun u : ℝ ↦ u) (fun _ ↦ 0) t dt 1 1 = 0 ∧
      centeredRHSCombo (fun u : ℝ ↦ u) (fun _ ↦ 0) t dt 1 1 ≠
        0 + dt ^ 2 * ((2 * (1 : ℝ) + 1 - 1 ^ 2) / 2) *
          (deriv (fun u : ℝ ↦ u) 0 + iteratedDeriv 2 (fun u : ℝ ↦ u) 0) := by
  have hd2 : iteratedDeriv 2 (fun u : ℝ ↦ u) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'']; simp
  refine ⟨by simp, fun h ↦ pow_ne_zero 2 hdt ?_⟩
  rw [centeredRHSCombo_def, hd2, deriv_id''] at h; linarith

/-- Full $O(\Delta t^2)$ local truncation error bound for smooth solutions of
$\varphi' = F \circ \varphi$ on $[t - \Delta t, t + \Delta t]$ under the $(\delta, \mu)$ scheme. -/
theorem abs_deltaMu_ode_truncation_le {F φ : ℝ → ℝ} {t dt δ μ M₁ M₂ M₃ K₁ K₂ : ℝ} (hdt : 0 < dt)
    (hδ : δ ∈ Set.Icc 0 1) (hφ : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hd : DifferentiableAt ℝ φ (t + δ * dt))
    (hode : ∀ s ∈ Set.Icc (t - dt) (t + dt), deriv φ s = F (φ s))
    (hM : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      |deriv φ s| ≤ M₁ ∧ |iteratedDeriv 2 φ s| ≤ M₂ ∧ |iteratedDeriv 3 φ s| ≤ M₃)
    (hF : ContDiff ℝ (2 : ℕ) F)
    (hK : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      |deriv F (φ s)| ≤ K₁ ∧ |iteratedDeriv 2 F (φ s)| ≤ K₂) :
    |centeredTimeDiff φ t dt δ - centeredRHSCombo F φ t dt δ μ| ≤
      (((|δ + 1 / 2| * (1 - δ) ^ 3 + 2 * δ ^ 4 + |δ - 1 / 2| * (1 + δ) ^ 3) / 6) * M₃ +
        ((|δ + μ| * (1 - δ) ^ 2 + |1 - δ - 2 * μ| * δ ^ 2 + |μ| * (1 + δ) ^ 2) / 2) *
          (K₁ * M₂ + K₂ * M₁ ^ 2)) * dt ^ 2 := by
  have htδ : t + δ * dt ∈ Set.Icc (t - dt) (t + dt) := ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩
  have h1 := abs_centeredTimeDiff_sub_deriv_le hdt hδ hφ hd fun s hs ↦ (hM s hs).2.2
  have h2 := abs_centeredRHSCombo_sub_eval_le (μ := μ) hδ hdt.le (hφ.of_le (by decide))
    (fun s hs ↦ ⟨(hM s hs).1, (hM s hs).2.1⟩) hF hK
  rw [show centeredTimeDiff φ t dt δ - centeredRHSCombo F φ t dt δ μ =
      (centeredTimeDiff φ t dt δ - deriv φ (t + δ * dt)) -
        (centeredRHSCombo F φ t dt δ μ - F (φ (t + δ * dt))) by rw [hode _ htδ]; ring]
  linarith [abs_sub (centeredTimeDiff φ t dt δ - deriv φ (t + δ * dt))
    (centeredRHSCombo F φ t dt δ μ - F (φ (t + δ * dt)))]

end CenteredTaylor

/-! ### Part 3: $\mathrm{SILF}2$ Centered-$t_n$ Taylor Analysis -/

section SILF2Taylor

/-- Centered two-step Leapfrog / $\mathrm{SILF}2$ time-difference operator
$\frac{\varphi(t + \Delta t) - \varphi(t - \Delta t)}{2\Delta t}$. -/
noncomputable def silf2TimeDiff (φ : ℝ → ℝ) (t dt : ℝ) : ℝ := (φ (t + dt) - φ (t - dt)) / (2 * dt)
/-- Definitional unfolding of `silf2TimeDiff`. -/
lemma silf2TimeDiff_def (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2TimeDiff φ t dt = (φ (t + dt) - φ (t - dt)) / (2 * dt) := by rfl
/-- Evaluation rule for `silf2TimeDiff`. -/
@[simp, grind =] lemma silf2TimeDiff_apply (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2TimeDiff φ t dt = (φ (t + dt) - φ (t - dt)) / (2 * dt) := by rfl

/-- Three-level $\nu$-stabilized state average $\nu\varphi(t + \Delta t) + (1 - 2\nu)\varphi(t) +
\nu\varphi(t - \Delta t)$ used in $\mathrm{SILF}2$. -/
noncomputable def silf2StabilizedAvg (ν : ℝ) (φ : ℝ → ℝ) (t dt : ℝ) : ℝ :=
  ν * φ (t + dt) + (1 - 2 * ν) * φ t + ν * φ (t - dt)
/-- Definitional unfolding of `silf2StabilizedAvg`. -/
lemma silf2StabilizedAvg_def (ν : ℝ) (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2StabilizedAvg ν φ t dt = ν * φ (t + dt) + (1 - 2 * ν) * φ t + ν * φ (t - dt) := by rfl
/-- Evaluation rule for `silf2StabilizedAvg`. -/
@[simp, grind =] lemma silf2StabilizedAvg_apply (ν : ℝ) (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2StabilizedAvg ν φ t dt = ν * φ (t + dt) + (1 - 2 * ν) * φ t + ν * φ (t - dt) := by rfl
/-- Perturbation-form identity matching the $\mathrm{SILF}2$ weak-form operator. -/
theorem silf2StabilizedAvg_eq_add_secondDiff (ν : ℝ) (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2StabilizedAvg ν φ t dt = φ t + ν * (φ (t + dt) - 2 * φ t + φ (t - dt)) := by
  rw [silf2StabilizedAvg_def]; ring

/-- `silf2TimeDiff` coincides with `centeredTimeDiff` at $\delta = 0$. -/
theorem silf2TimeDiff_eq_centeredTimeDiff_zero (φ : ℝ → ℝ) (t dt : ℝ) :
    silf2TimeDiff φ t dt = centeredTimeDiff φ t dt 0 := by
  rw [silf2TimeDiff_def, centeredTimeDiff_def, div_mul_eq_div_div]; congr 1; ring

/-- Second-order $O(\Delta t^2)$ accuracy of `silf2TimeDiff` around `deriv φ t`. -/
theorem abs_silf2TimeDiff_sub_deriv_le {φ : ℝ → ℝ} {t dt M₃ : ℝ} (hdt : 0 < dt)
    (hφ : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hM₃ : ∀ s ∈ Set.Icc (t - dt) (t + dt), |iteratedDeriv 3 φ s| ≤ M₃) :
    |silf2TimeDiff φ t dt - deriv φ t| ≤ (1 / 6) * M₃ * dt ^ 2 := by
  have hd : DifferentiableAt ℝ φ (t + 0 * dt) := by
    rw [zero_mul, add_zero]
    exact (hφ.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).differentiableAt (by decide)
  have h0 := abs_centeredTimeDiff_sub_deriv_le hdt ⟨le_rfl, zero_le_one⟩ hφ hd hM₃
  rw [← silf2TimeDiff_eq_centeredTimeDiff_zero, zero_mul, add_zero] at h0
  exact h0.trans_eq (by norm_num)

/-- Second-order $O(\Delta t^2)$ consistency bound for `silf2StabilizedAvg ν φ t dt` around
$\varphi(t)$ for all $\nu \in \mathbb{R}$ and $\Delta t \ge 0$. -/
theorem abs_silf2StabilizedAvg_sub_eval_le {φ : ℝ → ℝ} {ν t dt M₂ : ℝ} (hdt : 0 ≤ dt)
    (hφ : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hM₂ : ∀ s ∈ Set.Icc (t - dt) (t + dt), |iteratedDeriv 2 φ s| ≤ M₂) :
    |silf2StabilizedAvg ν φ t dt - φ t| ≤ |ν| * M₂ * dt ^ 2 := by
  have h0 := abs_centeredCombo_id_sub_eval_le (δ := 0) (μ := ν) ⟨le_rfl, zero_le_one⟩ hdt hφ
    fun ξ hξ ↦ hM₂ ξ (Set.Ioo_subset_Icc_self hξ)
  have heq : centeredRHSCombo id φ t dt 0 ν = silf2StabilizedAvg ν φ t dt := by simp
  rw [heq, zero_mul, add_zero] at h0
  exact h0.trans_eq (by rw [zero_add, sub_zero, zero_pow (by decide)]; ring)

/-- Third-order Taylor expansion of `silf2StabilizedAvg ν φ t dt` around $t$ with exact $\nu$-scaled
quadratic term $\nu \Delta t^2 \varphi''(t)$ and remainder $\frac{|\nu|}{3} M_3 \Delta t^3$. -/
theorem abs_silf2StabilizedAvg_sub_taylor2_le {φ : ℝ → ℝ} {ν t dt M₃ : ℝ} (hdt : 0 ≤ dt)
    (hφ : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc (t - dt) (t + dt)))
    (hM₃ : ∀ s ∈ Set.Icc (t - dt) (t + dt), |iteratedDeriv 3 φ s| ≤ M₃) :
    |silf2StabilizedAvg ν φ t dt - (φ t + ν * dt ^ 2 * iteratedDeriv 2 φ t)| ≤
      (|ν| / 3) * M₃ * dt ^ 3 := by
  have h0 := abs_centeredCombo_id_sub_taylor2_le (δ := 0) (μ := ν) (D₂ := iteratedDeriv 2 φ t)
    ⟨le_rfl, zero_le_one⟩ hdt hφ (fun _ ↦ by
      rw [zero_mul, add_zero]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        ((hφ.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by decide))
        ⟨by linarith, by linarith⟩) fun ξ hξ ↦ hM₃ ξ (Set.Ioo_subset_Icc_self hξ)
  have heq : centeredRHSCombo id φ t dt 0 ν = silf2StabilizedAvg ν φ t dt := by simp
  rw [heq, zero_mul, add_zero] at h0
  exact (le_of_eq_of_le (by congr 1; ring) h0).trans_eq
    (by rw [zero_add, sub_zero, zero_pow (by decide)]; ring)

/-- Concrete witness for the second Appendix A typographical discrepancy for $\psi(s) = s^2$,
$\nu \ne 1$, and $\Delta t \ne 0$. -/
theorem silf2StabilizedAvg_sq_ne_unscaled {ν : ℝ} (hν : ν ≠ 1) (t : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    silf2StabilizedAvg ν (fun s : ℝ ↦ s ^ 2) t dt =
        t ^ 2 + ν * dt ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t ∧
      silf2StabilizedAvg ν (fun s : ℝ ↦ s ^ 2) t dt ≠
        t ^ 2 + dt ^ 2 * iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t := by
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t = 2 := by
    have hd1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by ext s; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
  rw [hd2, silf2StabilizedAvg_def]; refine ⟨by ring, fun h ↦ hν ?_⟩
  rcases mul_eq_zero.mp (by linear_combination h : (ν - 1) * (2 * dt ^ 2) = 0) with hν0 | hdt0
  · linarith
  · exact False.elim (pow_ne_zero 2 hdt (by linarith))

end SILF2Taylor

end Papers.arxiv_2404_03603

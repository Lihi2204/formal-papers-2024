module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03917.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal Recovery of Fractional Derivatives in $L^2(\mathbb{R}^d)$

Exact optimal recovery error, characterization and existence of optimal Fourier multiplier
methods, and sharp Gagliardo–Nirenberg-type multiplicative inequalities for fractional
derivatives $D^\alpha$ from $L^2$-noisy Fourier transforms under generalized Laplace constraints
$\|\Lambda_\mu^{\nu/2} x\|_{L^2} \le 1$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Parameter definitions and multiplier family**: `absAlpha`, `alphaProdPow`,
   `lambda1FracDiff`, `lambda2FracDiff`, `optimalErrorFracDiffL2`, `sharpConstFracDiffL2`,
   `IsOptimalFracDiffMultiplier`, `canonicalFracDiffMultiplier`, and
   `fracDiffMultiplierRecoveryL2`.
2. **Main $L^2$ recovery theorem**: `optimalRecoveryError_fracDiff_L2_eq`,
   `methodError_fracDiffMultiplierRecoveryL2_eq`, `isOptimalFracDiffMultiplier_canonical`,
   `norm_opLambda_fracDiff_le`, `sharpConstFracDiffL2_le_of_bound`, and `theorem_3_fracDiff_L2`.
3. **Hilbert–Sobolev specialization ($\mu = 2\nu$)**: `norm_opLambda_genLaplace_two_mul_sq_eq_sum`
   and `corollary_4_fracDiff_L2_even`.

## Main declarations

- `Papers.arxiv_2404_03917.absAlpha`,
  `Papers.arxiv_2404_03917.alphaProdPow`,
  `Papers.arxiv_2404_03917.lambda1FracDiff`,
  `Papers.arxiv_2404_03917.lambda2FracDiff`,
  `Papers.arxiv_2404_03917.optimalErrorFracDiffL2`,
  `Papers.arxiv_2404_03917.sharpConstFracDiffL2`,
  `Papers.arxiv_2404_03917.IsOptimalFracDiffMultiplier`,
  `Papers.arxiv_2404_03917.canonicalFracDiffMultiplier`,
  `Papers.arxiv_2404_03917.fracDiffMultiplierRecoveryL2`,
  `Papers.arxiv_2404_03917.optimalRecoveryError_fracDiff_L2_eq`,
  `Papers.arxiv_2404_03917.methodError_fracDiffMultiplierRecoveryL2_eq`,
  `Papers.arxiv_2404_03917.isOptimalFracDiffMultiplier_canonical`,
  `Papers.arxiv_2404_03917.norm_opLambda_fracDiff_le`,
  `Papers.arxiv_2404_03917.sharpConstFracDiffL2_le_of_bound`,
  `Papers.arxiv_2404_03917.theorem_3_fracDiff_L2`,
  `Papers.arxiv_2404_03917.norm_opLambda_genLaplace_two_mul_sq_eq_sum`,
  `Papers.arxiv_2404_03917.lambda1FracDiff_two_mul_eq`,
  `Papers.arxiv_2404_03917.lambda2FracDiff_two_mul_eq`,
  `Papers.arxiv_2404_03917.corollary_4_fracDiff_L2_even`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 4,
  lines 522–682): `theorem_3_fracDiff_L2` and its component results.
- `main.tex` (`arXiv:2404.03917`, Section 4,
  lines 684–726): `norm_opLambda_genLaplace_two_mul_sq_eq_sum` and
  `corollary_4_fracDiff_L2_even`.

## Formalization Notes

- `main.tex` (`arXiv:2404.03917v1`, lines 534 and 697, Eq. (20)):
  the printed optimality inequality carries $\psi_\theta^\eta(\xi)$ instead of
  $\prod_{j=1}^d |\xi_j|^{2\alpha_j} = \|(i\xi)^\alpha\|^2$ used in the proof (`S(\xi)` on line
  646); formalized using `‖fracDiffSymbol d α ξ‖^2` and refuted in
  `Papers.arxiv_2404_03917.Errata`.
- `main.tex` (`arXiv:2404.03917v1`, lines 580–604): the extremal
  test function $x_\varepsilon$ writes
  $(1 + d\varepsilon^\nu (\delta^2/(2\pi)^d)^{\mu/(2\nu)})^{-1/2}$ instead of
  $(1 + d\varepsilon^\mu (\delta^2/(2\pi)^d)^{\mu/(2\nu)})^{-\nu/\mu}$ needed for
  $\|\Lambda_\mu^{\nu/2} x_\varepsilon\|_{L^2}^2 \le 1$; the proof here uses
  the corrected exponent $-\nu/\mu$, and the printed test function is refuted in
  `Papers.arxiv_2404_03917.Errata`.
- `main.tex` (`arXiv:2404.03917v1`, line 705, Corollary 4): the printed formula for
  $\lambda_2$ carries an extraneous factor of $|\alpha|$ in the numerator compared to the
  specialization of Theorem 3 at $\mu = 2\nu$; `corollary_4_fracDiff_L2_even` evaluates
  `lambda2FracDiff` at $\mu = 2\nu$ (verified in `lambda2FracDiff_two_mul_eq`), and the
  printed formula is refuted in `Papers.arxiv_2404_03917.Errata`.
- `main.tex` (`arXiv:2404.03917v1`, line 523, Theorem 3): the printed hypothesis
  $2\nu \ge \mu > 0$ is relaxed to $\mu > 0$ in `theorem_3_fracDiff_L2`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2404_03917

/-! ### Parameters and Optimal Multiplier Family for $D^\alpha$ in $L^2(\mathbb{R}^d)$ -/

section Definitions

/-- Multi-index order sum $|\alpha| = \sum_{j=1}^d \alpha_j$. -/
@[expose] def absAlpha {d : ℕ} (α : Fin d → ℝ) : ℝ := ∑ j : Fin d, α j

/-- Definitional unfolding of `absAlpha`. -/
theorem absAlpha_def {d : ℕ} (α : Fin d → ℝ) : absAlpha α = ∑ j : Fin d, α j := rfl

/-- Active-coordinate product $\prod_{\alpha_j \ne 0} \alpha_j^{\alpha_j / \mu}$. -/
@[expose] noncomputable def alphaProdPow {d : ℕ} (α : Fin d → ℝ) (μ : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / μ)

/-- Definitional unfolding of `alphaProdPow`. -/
theorem alphaProdPow_def {d : ℕ} (α : Fin d → ℝ) (μ : ℝ) :
    alphaProdPow α μ = ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / μ) :=
  rfl

/-- First Lagrange parameter $\lambda_1$ in the $L^2$ optimal recovery of $D^\alpha$. -/
@[expose] noncomputable def lambda1FracDiff (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) : ℝ :=
  (absAlpha α) ^ (-2 * absAlpha α / μ) / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
    ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) * (alphaProdPow α μ) ^ 2

/-- Definitional unfolding of `lambda1FracDiff`. -/
theorem lambda1FracDiff_def (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) :
    lambda1FracDiff d α μ ν δ =
      (absAlpha α) ^ (-2 * absAlpha α / μ) / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) * (alphaProdPow α μ) ^ 2 :=
  rfl

/-- Second Lagrange parameter $\lambda_2$ in the $L^2$ optimal recovery of $D^\alpha$. -/
@[expose] noncomputable def lambda2FracDiff (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) : ℝ :=
  (absAlpha α) ^ (-2 * absAlpha α / μ + 1) / ν *
    ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) * (alphaProdPow α μ) ^ 2

/-- Definitional unfolding of `lambda2FracDiff`. -/
theorem lambda2FracDiff_def (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) :
    lambda2FracDiff d α μ ν δ =
      (absAlpha α) ^ (-2 * absAlpha α / μ + 1) / ν *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) * (alphaProdPow α μ) ^ 2 :=
  rfl

/-- Exact optimal $L^2$ recovery error value for $D^\alpha$ under noise level $\delta$. -/
@[expose] noncomputable def optimalErrorFracDiffL2 (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) : ℝ :=
  (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - absAlpha α / ν) *
    (absAlpha α) ^ (-absAlpha α / μ) * alphaProdPow α μ

/-- Sharp constant in the multiplicative inequality for $\|D^\alpha x\|_{L^2}$. -/
@[expose] noncomputable def sharpConstFracDiffL2 (d : ℕ) (α : Fin d → ℝ) (μ ν : ℝ) : ℝ :=
  (absAlpha α) ^ (-absAlpha α / μ) / (2 * Real.pi) ^ ((d : ℝ) * (1 - absAlpha α / ν) / 2) *
    alphaProdPow α μ

/-- Pointwise optimality condition on a measurable Fourier multiplier
$a : \mathbb{R}^d \to \mathbb{C}$ for recovering $D^\alpha$ in $L^2(\mathbb{R}^d)$. -/
@[expose] noncomputable def IsOptimalFracDiffMultiplier (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Measurable a ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
    (∏ j : Fin d, |ξ j| ^ (2 * α j)) *
      (‖1 - a ξ‖ ^ 2 / (lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) +
        ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ)) ≤ 1

@[simp]
theorem isOptimalFracDiffMultiplier_iff {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsOptimalFracDiffMultiplier d α μ ν δ a ↔
      Measurable a ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
        (∏ j : Fin d, |ξ j| ^ (2 * α j)) *
          (‖1 - a ξ‖ ^ 2 / (lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) +
            ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ)) ≤ 1 :=
  Iff.rfl

/-- Canonical optimal Fourier multiplier
$a(\xi) = \frac{(2\pi)^d \lambda_1}{(2\pi)^d \lambda_1 + \lambda_2 \psi_\mu^\nu(\xi)}$. -/
@[expose] noncomputable def canonicalFracDiffMultiplier (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ) /
    ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ +
      lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) : ℝ)

@[simp]
theorem canonicalFracDiffMultiplier_apply (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    canonicalFracDiffMultiplier d α μ ν δ ξ =
      (((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ) /
        ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ +
          lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) : ℝ) :=
  rfl

/-- Fourier multiplier recovery operator $\widehat{m}(y) = F^{-1}(a(\cdot)(i\cdot)^\alpha y(\cdot))$
on $L^2(\mathbb{R}^d)$, extended by `0` when $a(\cdot)(i\cdot)^\alpha y(\cdot) \notin L^2$. -/
noncomputable def fracDiffMultiplierRecoveryL2 (d : ℕ) (α : Fin d → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : MemLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ) 2 volume then
    nonUnitaryFourierInvL2 d (h.toLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ))
  else 0

/-- Evaluation of `fracDiffMultiplierRecoveryL2` when the multiplied function lies in $L^2$. -/
theorem fracDiffMultiplierRecoveryL2_eq_of_memLp {d : ℕ} {α : Fin d → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    {y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : MemLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ) 2 volume) :
    fracDiffMultiplierRecoveryL2 d α a y =
      nonUnitaryFourierInvL2 d (h.toLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ)) := by
  classical simp [fracDiffMultiplierRecoveryL2, h]

/-- Evaluation of `fracDiffMultiplierRecoveryL2` outside $L^2$. -/
theorem fracDiffMultiplierRecoveryL2_eq_zero_of_not_memLp {d : ℕ} {α : Fin d → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    {y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : ¬ MemLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ) 2 volume) :
    fracDiffMultiplierRecoveryL2 d α a y = 0 := by
  classical simp [fracDiffMultiplierRecoveryL2, h]

end Definitions

/-! ### Algebraic Identities for Parameters and Symbols -/

section ParameterIdentities

private lemma rpow_two_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

private lemma alphaProdPow_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ j, 0 ≤ α j) (μ : ℝ) :
    0 < alphaProdPow α μ :=
  Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos
    (lt_of_le_of_ne (hα j) (Ne.symm (Finset.mem_filter.mp hj).2)) _

private lemma alphaProdPow_sq_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ j, 0 ≤ α j) (μ : ℝ) :
    (alphaProdPow α μ) ^ 2 =
      ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (2 * α j / μ) := by
  rw [alphaProdPow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [rpow_two_sq (hα j)]; congr 1; ring

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lambda1FracDiff_pos {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν) (hδ : 0 < δ) :
    0 < lambda1FracDiff d α μ ν δ := by
  have h1 : 0 < 1 - absAlpha α / ν := sub_pos.mpr ((div_lt_one (lt_trans hα_pos hαν)).mpr hαν)
  have hP := alphaProdPow_pos hα μ; rw [lambda1FracDiff]; positivity

private lemma lambda2FracDiff_pos {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν) (hδ : 0 < δ) :
    0 < lambda2FracDiff d α μ ν δ := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hP := alphaProdPow_pos hα μ; rw [lambda2FracDiff]; positivity

private lemma optimalErrorFracDiffL2_pos {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hδ : 0 < δ) :
    0 < optimalErrorFracDiffL2 d α μ ν δ := by
  have hP := alphaProdPow_pos hα μ; rw [optimalErrorFracDiffL2]; positivity

private lemma sharpConstFracDiffL2_pos {d : ℕ} {α : Fin d → ℝ} {μ ν : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) :
    0 < sharpConstFracDiffL2 d α μ ν := by
  have hP := alphaProdPow_pos hα μ; rw [sharpConstFracDiffL2]; positivity

private lemma optimalErrorFracDiffL2_eq_sharpConst_mul {d : ℕ} (α : Fin d → ℝ)
    (μ ν δ : ℝ) (hδ : 0 < δ) :
    optimalErrorFracDiffL2 d α μ ν δ =
      sharpConstFracDiffL2 d α μ ν * δ ^ (1 - absAlpha α / ν) := by
  have hB : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [optimalErrorFracDiffL2, sharpConstFracDiffL2, Real.div_rpow hδ.le hB.le,
    ← Real.rpow_mul Real.two_pi_pos.le,
    show (d : ℝ) / 2 * (1 - absAlpha α / ν) = (d : ℝ) * (1 - absAlpha α / ν) / 2 by ring]
  ring

private lemma lambda2_add_lambda1_mul_sq_eq {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν) (hδ : 0 < δ) :
    lambda2FracDiff d α μ ν δ + lambda1FracDiff d α μ ν δ * δ ^ 2 =
      (optimalErrorFracDiffL2 d α μ ν δ) ^ 2 := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hD : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hBD : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hB hD
  have hA_pow : (absAlpha α) ^ (-2 * absAlpha α / μ + 1) / ν =
      (absAlpha α) ^ (-2 * absAlpha α / μ) * (absAlpha α / ν) := by
    rw [Real.rpow_add hα_pos, Real.rpow_one]; ring
  have hBD_pow : ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) * δ ^ 2 / (2 * Real.pi) ^ d =
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) := by
    rw [Real.rpow_sub hBD, Real.rpow_one]; field_simp [hB.ne', hD.ne']
  have hrhs1 : ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - absAlpha α / ν)) ^ 2 =
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) := by
    have hbase : (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (2 : ℝ) =
        ((2 * Real.pi) ^ d / δ ^ 2)⁻¹ := by
      rw [Real.div_rpow hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _),
        ← Real.rpow_mul Real.two_pi_pos.le, div_mul_cancel₀ _ two_ne_zero,
        Real.rpow_natCast, Real.rpow_two, inv_div]
    rw [rpow_two_sq (by positivity), Real.rpow_mul (by positivity), hbase,
      Real.inv_rpow hBD.le, ← Real.rpow_neg hBD.le]; congr 1; ring
  have hrhs2 : ((absAlpha α) ^ (-absAlpha α / μ)) ^ 2 = (absAlpha α) ^ (-2 * absAlpha α / μ) := by
    rw [rpow_two_sq hα_pos.le]; congr 1; ring
  have hlhs : lambda2FracDiff d α μ ν δ + lambda1FracDiff d α μ ν δ * δ ^ 2 =
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
        (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 := by
    rw [lambda2FracDiff, lambda1FracDiff, hA_pow, ← hBD_pow]; ring
  rw [hlhs, optimalErrorFracDiffL2,
    mul_pow ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - absAlpha α / ν) * _) _,
    mul_pow ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - absAlpha α / ν)) _, hrhs1, hrhs2]

private lemma norm_fracDiffSymbol_sq {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fracDiffSymbol d α ξ‖ ^ 2 = ∏ j : Fin d, |ξ j| ^ (2 * α j) := by
  rw [norm_fracDiffSymbol, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ rpow_two_sq (abs_nonneg _) _

private lemma norm_genLaplaceSymbol_sq {d : ℕ} (μ ν : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 = (psiTheta d μ ξ) ^ ν := by
  rw [norm_genLaplaceSymbol, rpow_two_sq (psiTheta_nonneg d μ ξ), mul_div_cancel₀ _ two_ne_zero]

private lemma psiTheta_eq_zero_iff {d : ℕ} {μ : ℝ} (hμ_pos : 0 < μ)
    (ξ : EuclideanSpace ℝ (Fin d)) : psiTheta d μ ξ = 0 ↔ ξ = 0 := by
  change (∑ j : Fin d, |ξ j| ^ μ) ^ (2 / μ) = 0 ↔ ξ = 0
  rw [Real.rpow_eq_zero (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (div_pos two_pos hμ_pos).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  simp only [Finset.mem_univ, forall_true_left, Real.rpow_eq_zero (abs_nonneg _) hμ_pos.ne',
    abs_eq_zero]
  exact ⟨fun h ↦ by ext j; exact h j, fun h j ↦ by simp [h]⟩

private lemma prod_abs_rpow_eq_filter {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∏ j : Fin d, |ξ j| ^ (2 * α j)) =
      ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), |ξ j| ^ (2 * α j) := by
  symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]

private lemma prod_abs_rpow_eq_zero_of_zero {d : ℕ} {α : Fin d → ℝ} (hα_pos : 0 < absAlpha α) :
    (∏ j : Fin d, |(0 : EuclideanSpace ℝ (Fin d)) j| ^ (2 * α j)) = 0 := by
  obtain ⟨j₀, _, hj₀⟩ : ∃ j ∈ (Finset.univ : Finset (Fin d)), 0 < α j := by
    by_contra! hall; exact not_lt_of_ge (Finset.sum_nonpos hall) hα_pos
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  simp only [PiLp.zero_apply, abs_zero]
  exact Real.zero_rpow (mul_pos two_pos hj₀).ne'

private lemma measurable_psiTheta {d : ℕ} (μ : ℝ) : Measurable (psiTheta d μ) := by
  change Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ξ j| ^ μ) ^ (2 / μ)
  exact (Finset.measurable_sum (f := fun j (ξ : EuclideanSpace ℝ (Fin d)) ↦ |ξ j| ^ μ) _
    fun j _ ↦ (measurable_norm.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)).pow_const _).pow_const _

private lemma measurable_fracDiffSymbol {d : ℕ} (α : Fin d → ℝ) :
    Measurable (fracDiffSymbol d α) := by
  change Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
    ∏ j : Fin d, (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ)
  exact Finset.measurable_prod
    (f := fun j (ξ : EuclideanSpace ℝ (Fin d)) ↦ (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ)) _
    fun j _ ↦ (measurable_const.mul (Complex.measurable_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))).pow_const _

private lemma integrable_norm_sq_lp {d : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) volume := by
  simpa using (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)

private lemma canonical_bracket_eq {L1 L2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) :
    ‖1 - ((L1 / (L1 + L2) : ℝ) : ℂ)‖ ^ 2 / L2 +
      ‖((L1 / (L1 + L2) : ℝ) : ℂ)‖ ^ 2 / L1 = 1 / (L1 + L2) := by
  have hden : 0 < L1 + L2 := add_pos hL1 hL2
  have h1 : 1 - ((L1 / (L1 + L2) : ℝ) : ℂ) = ((L2 / (L1 + L2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; field_simp [hden.ne']; ring
  rw [h1, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hL2.le hden.le),
    Real.norm_of_nonneg (div_nonneg hL1.le hden.le)]
  field_simp [hL1.ne', hL2.ne', hden.ne']; ring

end ParameterIdentities

/-! ### Lower Bound via Concentrated Ball Test Functions -/

section LowerBound

private noncomputable def extremalScale (d : ℕ) (α : Fin d → ℝ) (μ ν δ : ℝ) : ℝ :=
  (absAlpha α) ^ (-(1 / μ)) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν))

private noncomputable def extremalCenter (d : ℕ) (α : Fin d → ℝ) (μ ν δ ε : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
    extremalScale d α μ ν δ * (α j) ^ (1 / μ) - if 0 < α j then ε else 0

private noncomputable def extremalNormFactor (d : ℕ) (μ ν δ ε : ℝ) : ℝ :=
  δ * (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (-ν / μ)

private lemma extremalScale_pos {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα_pos : 0 < absAlpha α) (hδ : 0 < δ) : 0 < extremalScale d α μ ν δ := by
  rw [extremalScale]; positivity

private lemma extremalNormFactor_pos {d : ℕ} {μ ν δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    0 < extremalNormFactor d μ ν δ ε := by
  rw [extremalNormFactor]; positivity

private lemma extremalNormFactor_le_delta {d : ℕ} {μ ν δ ε : ℝ}
    (hμ_pos : 0 < μ) (hν : 0 < ν) (hδ : 0 < δ) (hε : 0 < ε) :
    extremalNormFactor d μ ν δ ε ≤ δ := by
  have hbase : 1 ≤ 1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν)) := by
    have : 0 ≤ (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν)) := by positivity
    linarith
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hbase
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) hμ_pos.le)
  rw [extremalNormFactor]; nlinarith

private lemma extremalCenter_apply_of_pos {d : ℕ} {α : Fin d → ℝ} {μ ν δ ε : ℝ}
    {j : Fin d} (hj : 0 < α j) :
    extremalCenter d α μ ν δ ε j = extremalScale d α μ ν δ * (α j) ^ (1 / μ) - ε := by
  simp [extremalCenter, hj]

private lemma extremalCenter_apply_of_zero {d : ℕ} {α : Fin d → ℝ} {μ ν δ ε : ℝ}
    (hμ_pos : 0 < μ) {j : Fin d} (hj : α j = 0) :
    extremalCenter d α μ ν δ ε j = 0 := by
  change extremalScale d α μ ν δ * (α j) ^ (1 / μ) - (if 0 < α j then ε else 0) = 0
  simp only [hj, lt_self_iff_false, ↓reduceIte, sub_zero, mul_eq_zero]
  exact Or.inr (Real.zero_rpow (one_div_ne_zero hμ_pos.ne'))

private lemma psiTheta_pow_le_on_ball {d : ℕ} {α : Fin d → ℝ} {μ ν δ ε : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hμ_pos : 0 < μ)
    (hν : 0 < ν) (hδ : 0 < δ) (hε : 0 < ε)
    (hε_small : ∀ j, 0 < α j → 2 * ε < extremalScale d α μ ν δ * (α j) ^ (1 / μ))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.ball (extremalCenter d α μ ν δ ε) ε) :
    (psiTheta d μ ξ) ^ ν ≤
      ((2 * Real.pi) ^ d / δ ^ 2) *
        (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (2 * ν / μ) := by
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hD : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hBD : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hB hD
  have hDB : 0 < δ ^ 2 / (2 * Real.pi) ^ d := div_pos hD hB
  have hκ := extremalScale_pos (d := d) (α := α) (μ := μ) (ν := ν) hα_pos hδ
  have hcoord : ∀ j : Fin d, |ξ j - extremalCenter d α μ ν δ ε j| ≤ ε := fun j ↦
    le_trans (PiLp.norm_apply_le (ξ - extremalCenter d α μ ν δ ε) j) (Metric.mem_ball.mp hξ).le
  have hterm : ∀ j : Fin d,
      |ξ j| ^ μ ≤ (absAlpha α)⁻¹ * ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) * α j + ε ^ μ := by
    intro j
    by_cases hj : 0 < α j
    · have hsub := hcoord j; rw [extremalCenter_apply_of_pos hj, abs_le] at hsub
      have h2ε := hε_small j hj
      have hξ_le : |ξ j| ≤ extremalScale d α μ ν δ * (α j) ^ (1 / μ) := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hrpow := Real.rpow_le_rpow (abs_nonneg _) hξ_le hμ_pos.le
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg (hα j) _), ← Real.rpow_mul (hα j),
        one_div_mul_cancel hμ_pos.ne', Real.rpow_one, extremalScale,
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hBD.le _),
        ← Real.rpow_mul hα_pos.le, neg_mul, one_div_mul_cancel hμ_pos.ne',
        Real.rpow_neg_one, ← Real.rpow_mul hBD.le, one_div_mul_eq_div] at hrpow
      linarith [Real.rpow_nonneg hε.le μ]
    · have hj0 : α j = 0 := le_antisymm (not_lt.mp hj) (hα j)
      have hrpow := Real.rpow_le_rpow (abs_nonneg _)
        (by simpa [extremalCenter_apply_of_zero hμ_pos hj0] using hcoord j) hμ_pos.le
      have h0 : 0 ≤ (absAlpha α)⁻¹ * ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) * α j := by
        positivity
      linarith
  have hsum : ∑ j : Fin d, |ξ j| ^ μ ≤
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) *
        (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) := by
    have hinv : (absAlpha α)⁻¹ * ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) * absAlpha α =
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) := by
      rw [mul_comm (absAlpha α)⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one]
    have hrecip : ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) *
        (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν)) = 1 := by
      rw [← Real.mul_rpow hBD.le hDB.le, div_mul_div_cancel₀ hD.ne', div_self hB.ne', Real.one_rpow]
    calc ∑ j : Fin d, |ξ j| ^ μ
        ≤ ∑ j : Fin d,
            ((absAlpha α)⁻¹ * ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) * α j + ε ^ μ) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) *
            (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          change _ * absAlpha α + _ = _; rw [hinv]
          linear_combination ((d : ℝ) * ε ^ μ) * hrecip.symm
  change ((∑ j : Fin d, |ξ j| ^ μ) ^ (2 / μ)) ^ ν ≤ _
  rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    show 2 / μ * ν = 2 * ν / μ by ring]
  calc (∑ j : Fin d, |ξ j| ^ μ) ^ (2 * ν / μ)
      ≤ (((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) *
          (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν)))) ^ (2 * ν / μ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum (by positivity)
    _ = ((2 * Real.pi) ^ d / δ ^ 2) *
          (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (2 * ν / μ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hBD.le _) (by positivity), ← Real.rpow_mul hBD.le,
          show μ / (2 * ν) * (2 * ν / μ) = 1 by field_simp [hμ_pos.ne', hν.ne'], Real.rpow_one]

private lemma prod_abs_rpow_ge_on_ball {d : ℕ} {α : Fin d → ℝ} {μ ν δ ε : ℝ}
    (hα : ∀ j, 0 ≤ α j)
    (hε_small : ∀ j, 0 < α j → 2 * ε < extremalScale d α μ ν δ * (α j) ^ (1 / μ))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.ball (extremalCenter d α μ ν δ ε) ε) :
    (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
        (extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε) ^ (2 * α j)) ≤
      ∏ j : Fin d, |ξ j| ^ (2 * α j) := by
  rw [prod_abs_rpow_eq_filter]
  refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hj
    exact Real.rpow_nonneg (by linarith [hε_small j (lt_of_le_of_ne (hα j) (Ne.symm hj.2))]) _
  · rw [Finset.mem_filter] at hj
    have hj_pos : 0 < α j := lt_of_le_of_ne (hα j) (Ne.symm hj.2)
    have hsub : |ξ j - extremalCenter d α μ ν δ ε j| ≤ ε :=
      le_trans (PiLp.norm_apply_le (ξ - extremalCenter d α μ ν δ ε) j)
        (Metric.mem_ball.mp hξ).le
    rw [extremalCenter_apply_of_pos hj_pos, abs_le] at hsub; have h2ε := hε_small j hj_pos
    have hlow : extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε ≤ |ξ j| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact Real.rpow_le_rpow (by linarith) hlow (by linarith)

private lemma memLp_mul_indicatorConstLp_of_bounded {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu_meas : Measurable u) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hμs : volume s ≠ ∞) {M : ℝ} (hM : ∀ ξ ∈ s, ‖u ξ‖ ≤ M) (c : ℂ) :
    MemLp (fun ξ ↦ u ξ * indicatorConstLp 2 hs hμs c ξ) 2 volume := by
  refine (Lp.memLp (indicatorConstLp 2 hs hμs c)).of_le_mul (c := max M 0)
    (hu_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hμs) (c := c)] with
    ξ hξ
  rw [norm_mul, hξ]
  by_cases hξs : ξ ∈ s
  · rw [Set.indicator_of_mem hξs]
    exact mul_le_mul_of_nonneg_right ((hM ξ hξs).trans (le_max_left M 0)) (norm_nonneg c)
  · rw [Set.indicator_of_notMem hξs]; simp

private lemma supremum_lower_bound_fracDiff_L2 {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hbound : ∀ x ∈ recoveryClass (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2,
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx → ‖fx‖ ≤ δ →
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤ B) :
    optimalErrorFracDiffL2 d α μ ν δ ≤ B := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hD : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hBD : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hB hD
  have hκ := extremalScale_pos (d := d) (α := α) (μ := μ) (ν := ν) hα_pos hδ
  have hφ_meas : Measurable (genLaplaceSymbol d μ ν) :=
    Complex.measurable_ofReal.comp ((measurable_psiTheta μ).pow_const _)
  have h_test : ∀ ε : ℝ, 0 < ε →
      (∀ j, 0 < α j → 2 * ε < extremalScale d α μ ν δ * (α j) ^ (1 / μ)) →
      ((2 * Real.pi) ^ d)⁻¹ * (extremalNormFactor d μ ν δ ε) ^ 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
          (extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε) ^ (2 * α j)) ≤ B ^ 2 := by
    intro ε hε hε_small
    set ξ₀ := extremalCenter d α μ ν δ ε
    set s := Metric.ball ξ₀ ε
    have hs_meas : MeasurableSet s := measurableSet_ball
    have hs_lt_top : volume s < ∞ := measure_ball_lt_top
    have hvol_pos : 0 < volume.real s :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε)).ne'
        hs_lt_top.ne
    set c : ℂ := ((extremalNormFactor d μ ν δ ε / Real.sqrt (volume.real s) : ℝ) : ℂ)
    set fx := indicatorConstLp 2 hs_meas hs_lt_top.ne c
    have hc_nonneg : 0 ≤ extremalNormFactor d μ ν δ ε / Real.sqrt (volume.real s) := by
      have := extremalNormFactor_pos (d := d) (μ := μ) (ν := ν) hδ hε; positivity
    have hnorm_c : ‖c‖ = extremalNormFactor d μ ν δ ε / Real.sqrt (volume.real s) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    have hnorm_c_sq : ‖c‖ ^ 2 = (extremalNormFactor d μ ν δ ε) ^ 2 / volume.real s := by
      rw [hnorm_c, div_pow, Real.sq_sqrt hvol_pos.le]
    have hnorm_fx : ‖fx‖ = extremalNormFactor d μ ν δ ε := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), hnorm_c]
      simp only [ENNReal.toReal_ofNat]; rw [← Real.sqrt_eq_rpow]
      exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hvol_pos)
    have hφ_bd : ∀ ξ ∈ s, ‖genLaplaceSymbol d μ ν ξ‖ ≤
        Real.sqrt (((2 * Real.pi) ^ d / δ ^ 2) *
          (1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (2 * ν / μ)) := by
      intro ξ hξ
      rw [norm_genLaplaceSymbol, ← Real.sqrt_sq (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) _),
        rpow_two_sq (psiTheta_nonneg d μ ξ), mul_div_cancel₀ _ two_ne_zero]
      exact Real.sqrt_le_sqrt (psiTheta_pow_le_on_ball hα hα_pos hμ_pos hν hδ hε hε_small hξ)
    have hψ_bd : ∀ ξ ∈ s, ‖fracDiffSymbol d α ξ‖ ≤
        ∏ j : Fin d, (extremalScale d α μ ν δ * (α j) ^ (1 / μ) + ε) ^ (α j) := by
      intro ξ hξ; rw [norm_fracDiffSymbol]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun j _ ↦ ?_)
      have hcoord : |ξ j - ξ₀ j| ≤ ε :=
        le_trans (PiLp.norm_apply_le (ξ - ξ₀) j) (Metric.mem_ball.mp hξ).le
      have hc_le : |ξ₀ j| ≤ extremalScale d α μ ν δ * (α j) ^ (1 / μ) := by
        by_cases hj : 0 < α j
        · have h2ε := hε_small j hj
          rw [show ξ₀ j = _ from extremalCenter_apply_of_pos hj, abs_of_nonneg (by linarith)]
          linarith
        · have hj0 : α j = 0 := le_antisymm (not_lt.mp hj) (hα j)
          rw [show ξ₀ j = 0 from extremalCenter_apply_of_zero hμ_pos hj0, abs_zero]; positivity
      have hξ_le : |ξ j| ≤ extremalScale d α μ ν δ * (α j) ^ (1 / μ) + ε := by
        calc |ξ j| = |(ξ j - ξ₀ j) + ξ₀ j| := by ring_nf
          _ ≤ |ξ j - ξ₀ j| + |ξ₀ j| := abs_add_le _ _
          _ ≤ extremalScale d α μ ν δ * (α j) ^ (1 / μ) + ε := by linarith
      exact Real.rpow_le_rpow (abs_nonneg _) hξ_le (hα j)
    have hmem_φ := memLp_mul_indicatorConstLp_of_bounded hφ_meas hs_meas hs_lt_top.ne hφ_bd c
    have hmem_ψ := memLp_mul_indicatorConstLp_of_bounded (measurable_fracDiffSymbol α) hs_meas
      hs_lt_top.ne hψ_bd c
    set φfx := hmem_φ.toLp (fun ξ ↦ genLaplaceSymbol d μ ν ξ * fx ξ)
    set ψfx := hmem_ψ.toLp (fun ξ ↦ fracDiffSymbol d α ξ * fx ξ)
    set x := mkOfFourierRep fx
    have hD_sq : ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ 2 ≤ 1 := by
      rw [norm_opD_sq_eq (hasFourierRepLp_mkOfFourierRep fx) hmem_φ.coeFn_toLp hmem_ψ.coeFn_toLp,
        ← Lp.integral_norm_sq_eq_norm_sq φfx]
      set R := 1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))
      set Bφ := ((2 * Real.pi) ^ d / δ ^ 2) * R ^ (2 * ν / μ) * ‖c‖ ^ 2
      have hae_le : ∀ᵐ ξ, ‖φfx ξ‖ ^ 2 ≤ s.indicator (fun _ ↦ Bφ) ξ := by
        filter_upwards [hmem_φ.coeFn_toLp,
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hs_lt_top.ne) (c := c)]
          with ξ h1 h2
        rw [h1, norm_mul, mul_pow, h2]
        by_cases hξs : ξ ∈ s
        · rw [Set.indicator_of_mem hξs, Set.indicator_of_mem hξs, norm_genLaplaceSymbol_sq]
          exact mul_le_mul_of_nonneg_right
            (psiTheta_pow_le_on_ball hα hα_pos hμ_pos hν hδ hε hε_small hξs) (sq_nonneg _)
        · simp [hξs]
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hpow_cancel : R ^ (2 * ν / μ) * (R ^ (-ν / μ)) ^ 2 = 1 := by
        rw [rpow_two_sq hR_pos.le, ← Real.rpow_add hR_pos,
          show 2 * ν / μ + 2 * (-ν / μ) = 0 by ring, Real.rpow_zero]
      calc ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖φfx ξ‖ ^ 2
          ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, s.indicator (fun _ ↦ Bφ) ξ :=
            mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_norm_sq_lp φfx)
              ((integrableOn_const hs_lt_top.ne).integrable_indicator hs_meas) hae_le)
              (by positivity)
        _ = ((2 * Real.pi) ^ d)⁻¹ * (2 * Real.pi) ^ d * ((δ ^ 2)⁻¹ * δ ^ 2) *
              (volume.real s * (volume.real s)⁻¹) * (R ^ (2 * ν / μ) * (R ^ (-ν / μ)) ^ 2) := by
              rw [integral_indicator_const Bφ hs_meas, smul_eq_mul]
              dsimp [Bφ]; rw [hnorm_c_sq, extremalNormFactor]; ring
        _ = 1 := by
              rw [inv_mul_cancel₀ hB.ne', inv_mul_cancel₀ hD.ne', mul_inv_cancel₀ hvol_pos.ne',
                hpow_cancel]; ring
    have hx_mem : x ∈ recoveryClass (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 :=
      ⟨admissiblePoint_mkOfFourierRep hmem_φ.coeFn_toLp hmem_ψ.coeFn_toLp,
        by nlinarith [norm_nonneg (opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x)]⟩
    have hreal_le := hbound x hx_mem fx (hasFourierRepLp_mkOfFourierRep fx)
      (hnorm_fx.le.trans (extremalNormFactor_le_delta (d := d) hμ_pos hν hδ hε))
    set L := ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
      (extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε) ^ (2 * α j)
    have hae_ge : ∀ᵐ ξ, s.indicator (fun _ ↦ L * ‖c‖ ^ 2) ξ ≤ ‖ψfx ξ‖ ^ 2 := by
      filter_upwards [hmem_ψ.coeFn_toLp,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs_meas) (hμs := hs_lt_top.ne) (c := c)]
        with ξ h1 h2
      rw [h1, norm_mul, mul_pow, norm_fracDiffSymbol_sq, h2]
      by_cases hξs : ξ ∈ s
      · rw [Set.indicator_of_mem hξs, Set.indicator_of_mem hξs]
        exact mul_le_mul_of_nonneg_right (prod_abs_rpow_ge_on_ball hα hε_small hξs) (sq_nonneg _)
      · simp [hξs]
    have hΛ_ge : ((2 * Real.pi) ^ d)⁻¹ * (extremalNormFactor d μ ν δ ε) ^ 2 * L ≤
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ 2 := by
      rw [norm_opLambda_sq_eq (hasFourierRepLp_mkOfFourierRep fx)
        hmem_φ.coeFn_toLp hmem_ψ.coeFn_toLp, ← Lp.integral_norm_sq_eq_norm_sq ψfx]
      calc ((2 * Real.pi) ^ d)⁻¹ * (extremalNormFactor d μ ν δ ε) ^ 2 * L
          = ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, s.indicator (fun _ ↦ L * ‖c‖ ^ 2) ξ := by
            rw [integral_indicator_const _ hs_meas, smul_eq_mul, hnorm_c_sq]
            field_simp [hvol_pos.ne']
        _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖ψfx ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (integral_mono_ae
              ((integrableOn_const hs_lt_top.ne).integrable_indicator hs_meas)
              (integrable_norm_sq_lp ψfx) hae_ge) (by positivity)
    exact hΛ_ge.trans (pow_le_pow_left₀ (norm_nonneg _) hreal_le 2)
  suffices hsq : (optimalErrorFracDiffL2 d α μ ν δ) ^ 2 ≤ B ^ 2 by
    have hE : 0 ≤ optimalErrorFracDiffL2 d α μ ν δ := (optimalErrorFracDiffL2_pos hα hα_pos hδ).le
    exact (sq_le_sq₀ hE hB_nonneg).mp hsq
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((2 * Real.pi) ^ d)⁻¹ * (extremalNormFactor d μ ν δ ε) ^ 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
          (extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε) ^ (2 * α j)) ≤ B ^ 2 := by
    have hall : ∀ j : Fin d, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < α j → 2 * ε < extremalScale d α μ ν δ * (α j) ^ (1 / μ) := by
      intro j
      by_cases hj : 0 < α j
      · have hpos : 0 < extremalScale d α μ ν δ * (α j) ^ (1 / μ) / 2 := by positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε _; linarith [hε.2]
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hj
    filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hall] with ε hε hε_small
    exact h_test ε hε hε_small
  have htend_base : Tendsto
      (fun ε : ℝ ↦ 1 + (d : ℝ) * ε ^ μ * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h' := Tendsto.mono_left
        ((Real.continuous_rpow_const hμ_pos.le).continuousAt (x := (0 : ℝ))).tendsto
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Real.zero_rpow hμ_pos.ne'] at h'
    simpa using ((tendsto_const_nhds.mul h0).mul tendsto_const_nhds).const_add (1 : ℝ)
  have htend_norm : Tendsto (fun ε : ℝ ↦ (extremalNormFactor d μ ν δ ε) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (δ ^ 2)) := by
    have hpow := (Real.continuousAt_rpow_const (1 : ℝ) (-ν / μ) (Or.inl one_ne_zero)).tendsto.comp
      htend_base
    simpa [extremalNormFactor, Function.comp_def] using (tendsto_const_nhds.mul hpow).pow 2
  have htend_prod : Tendsto
      (fun ε : ℝ ↦ ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
        (extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε) ^ (2 * α j))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
        (extremalScale d α μ ν δ * (α j) ^ (1 / μ)) ^ (2 * α j))) := by
    refine tendsto_finsetProd _ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj_pos : 0 < α j := lt_of_le_of_ne (hα j) (Ne.symm hj.2)
    have h2 : Tendsto (fun ε : ℝ ↦ (2 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h' := Tendsto.mul (tendsto_const_nhds (x := (2 : ℝ)))
        (Tendsto.mono_left (continuous_id.continuousAt (x := (0 : ℝ))).tendsto
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      simpa using h'
    have hlin : Tendsto (fun ε : ℝ ↦ extremalScale d α μ ν δ * (α j) ^ (1 / μ) - 2 * ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (extremalScale d α μ ν δ * (α j) ^ (1 / μ))) := by
      simpa using tendsto_const_nhds.sub h2
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).tendsto.comp hlin
  have htend := ((tendsto_const_nhds (x := ((2 * Real.pi) ^ d)⁻¹)).mul htend_norm).mul htend_prod
  have hlim_eq : ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 *
      (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
        (extremalScale d α μ ν δ * (α j) ^ (1 / μ)) ^ (2 * α j)) =
      (optimalErrorFracDiffL2 d α μ ν δ) ^ 2 := by
    have hsum_filter : ∑ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), 2 * α j = 2 * absAlpha α := by
      rw [← Finset.mul_sum]; congr 1; rw [absAlpha]
      exact Finset.sum_subset (Finset.filter_subset (fun j ↦ α j ≠ 0) Finset.univ)
        fun j _ hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
    have hprod_split :
        (∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0),
          (extremalScale d α μ ν δ * (α j) ^ (1 / μ)) ^ (2 * α j)) =
        (extremalScale d α μ ν δ) ^ (2 * absAlpha α) * (alphaProdPow α μ) ^ 2 := by
      rw [alphaProdPow_sq_eq hα μ, ← hsum_filter, Real.rpow_sum_of_pos hκ,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg (hα j) _), ← Real.rpow_mul (hα j)]
      congr 2; field_simp [hμ_pos.ne']
    have hκ_pow : (extremalScale d α μ ν δ) ^ (2 * absAlpha α) =
        (absAlpha α) ^ (-2 * absAlpha α / μ) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) := by
      rw [extremalScale, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hBD.le _),
        ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hBD.le,
        show -(1 / μ) * (2 * absAlpha α) = -2 * absAlpha α / μ by ring,
        show 1 / (2 * ν) * (2 * absAlpha α) = absAlpha α / ν by field_simp [hν.ne']]
    rw [hprod_split, hκ_pow, ← lambda2_add_lambda1_mul_sq_eq hα_pos hαν hδ,
      lambda2FracDiff, lambda1FracDiff]
    have hA_pow : (absAlpha α) ^ (-2 * absAlpha α / μ + 1) / ν =
        (absAlpha α) ^ (-2 * absAlpha α / μ) * (absAlpha α / ν) := by
      rw [Real.rpow_add hα_pos, Real.rpow_one]; ring
    have hBD_pow : ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) * δ ^ 2 / (2 * Real.pi) ^ d =
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) := by
      rw [Real.rpow_sub hBD, Real.rpow_one]; field_simp [hB.ne', hD.ne']
    rw [hA_pow, ← hBD_pow]; ring
  rw [hlim_eq] at htend
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev

private lemma optimalRecoveryError_fracDiff_L2_ge {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ) :
    ENNReal.ofReal (optimalErrorFracDiffL2 d α μ ν δ) ≤
      optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ := by
  by_cases htop : optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ = ⊤
  · simp [htop]
  refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr ?_
  refine supremum_lower_bound_fracDiff_L2 hα hα_pos hαν hμ_pos hδ ENNReal.toReal_nonneg ?_
  intro x hx fx hfx hfx_norm
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
    (norm_opLambda_le_optimalRecoveryError hx hfx hfx_norm)

end LowerBound

/-! ### Nonemptiness of the Optimal Multiplier Family via Weighted AM-GM -/

section CanonicalMultiplier

/-- **Theorem 3(c)**: The canonical rational multiplier `canonicalFracDiffMultiplier` satisfies the
pointwise optimality condition `IsOptimalFracDiffMultiplier` (nonemptiness of the optimal
multiplier family). -/
theorem isOptimalFracDiffMultiplier_canonical {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ) :
    IsOptimalFracDiffMultiplier d α μ ν δ (canonicalFracDiffMultiplier d α μ ν δ) := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hBD : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hB (sq_pos_of_pos hδ)
  have hL1_pos : 0 < (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ :=
    mul_pos hB (lambda1FracDiff_pos hα hα_pos hαν hδ)
  have hL2_base : 0 < lambda2FracDiff d α μ ν δ := lambda2FracDiff_pos hα hα_pos hαν hδ
  have hP_pos : 0 < alphaProdPow α μ := alphaProdPow_pos hα μ
  refine ⟨?_, fun ξ ↦ ?_⟩
  · unfold canonicalFracDiffMultiplier
    exact Complex.measurable_ofReal.comp (measurable_const.div (measurable_const.add
      (measurable_const.mul ((measurable_psiTheta μ).pow_const _))))
  · by_cases hξ0 : ξ = 0
    · subst hξ0; rw [prod_abs_rpow_eq_zero_of_zero hα_pos, zero_mul]; exact zero_le_one
    · have hψ_pos : 0 < psiTheta d μ ξ := lt_of_le_of_ne (psiTheta_nonneg d μ ξ)
        (Ne.symm ((psiTheta_eq_zero_iff hμ_pos ξ).not.mpr hξ0))
      set L1 := (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ
      set L2 := lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν
      have hL2_pos : 0 < L2 := mul_pos hL2_base (Real.rpow_pos_of_pos hψ_pos ν)
      have hden_pos : 0 < L1 + L2 := add_pos hL1_pos hL2_pos
      rw [canonicalFracDiffMultiplier_apply, canonical_bracket_eq hL1_pos hL2_pos,
        ← mul_div_assoc, mul_one, div_le_one hden_pos]
      by_cases hzero_coord : ∃ j : Fin d, 0 < α j ∧ ξ j = 0
      · obtain ⟨j₀, hj₀_pos, hξj₀⟩ := hzero_coord
        have hprod0 : (∏ j : Fin d, |ξ j| ^ (2 * α j)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [hξj₀, abs_zero]; exact Real.zero_rpow (mul_pos two_pos hj₀_pos).ne'
        rw [hprod0]; exact hden_pos.le
      · push Not at hzero_coord
        set S := Finset.univ.filter (fun j : Fin d ↦ α j ≠ 0)
        have hsum_S : ∑ j ∈ S, α j = absAlpha α := by
          rw [absAlpha]
          exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
        have hamgm_multi := Real.geom_mean_le_arith_mean_weighted S
          (fun j ↦ α j / absAlpha α) (fun j ↦ |ξ j| ^ μ / α j)
          (fun j _ ↦ div_nonneg (hα j) hα_pos.le)
          (by rw [← Finset.sum_div, hsum_S, div_self hα_pos.ne'])
          (fun j _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hα j))
        have harith_le : ∑ j ∈ S, (α j / absAlpha α) * (|ξ j| ^ μ / α j) ≤
            (absAlpha α)⁻¹ * (psiTheta d μ ξ) ^ (μ / 2) := by
          have hsum_eq : ∑ j ∈ S, (α j / absAlpha α) * (|ξ j| ^ μ / α j) =
              (absAlpha α)⁻¹ * ∑ j ∈ S, |ξ j| ^ μ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            field_simp [hα_pos.ne', hj]
          have hψ_half : (psiTheta d μ ξ) ^ (μ / 2) = ∑ j : Fin d, |ξ j| ^ μ := by
            change ((∑ j : Fin d, |ξ j| ^ μ) ^ (2 / μ)) ^ (μ / 2) = ∑ j : Fin d, |ξ j| ^ μ
            rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              show 2 / μ * (μ / 2) = 1 by field_simp [hμ_pos.ne'], Real.rpow_one]
          rw [hsum_eq, hψ_half]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr hα_pos.le)
        have hrpow_multi := Real.rpow_le_rpow
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg
            (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hα j)) _)
          (hamgm_multi.trans harith_le) (div_nonneg (mul_nonneg two_pos.le hα_pos.le) hμ_pos.le)
        have hlhs_multi : (∏ j ∈ S, (|ξ j| ^ μ / α j) ^ (α j / absAlpha α)) ^
            (2 * absAlpha α / μ) = (∏ j : Fin d, |ξ j| ^ (2 * α j)) / (alphaProdPow α μ) ^ 2 := by
          rw [prod_abs_rpow_eq_filter, alphaProdPow_sq_eq hα μ, finset_prod_rpow_nonneg _ _
            (fun j _ ↦ Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hα j)) _),
            ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj_pos : 0 < α j := lt_of_le_of_ne (hα j) (Ne.symm hj)
          have hξ_pos : 0 < |ξ j| := abs_pos.mpr (hzero_coord j hj_pos)
          rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hj_pos.le),
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hj_pos.le,
            ← Real.rpow_mul (abs_nonneg _)]
          congr 1
          · congr 1; field_simp [hα_pos.ne', hμ_pos.ne']
          · congr 1; field_simp [hα_pos.ne', hμ_pos.ne']
        have hrhs_multi : ((absAlpha α)⁻¹ * (psiTheta d μ ξ) ^ (μ / 2)) ^ (2 * absAlpha α / μ) =
            (absAlpha α) ^ (-2 * absAlpha α / μ) * (psiTheta d μ ξ) ^ (absAlpha α) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) _),
            Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le,
            ← Real.rpow_mul (psiTheta_nonneg d μ ξ)]
          congr 1
          · congr 1; ring
          · congr 1; field_simp [hμ_pos.ne']
        rw [hlhs_multi, hrhs_multi] at hrpow_multi
        have hstep1 : (∏ j : Fin d, |ξ j| ^ (2 * α j)) ≤
            (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
              (psiTheta d μ ξ) ^ (absAlpha α) := by
          have := (div_le_iff₀ (sq_pos_of_pos hP_pos)).mp hrpow_multi; linarith
        have hamgm2 := Real.geom_mean_le_arith_mean2_weighted
          (sub_nonneg.mpr ((div_le_one hν).mpr hαν.le)) (div_nonneg hα_pos.le hν.le)
          hBD.le (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν) (sub_add_cancel 1 (absAlpha α / ν))
        rw [← Real.rpow_mul (psiTheta_nonneg d μ ξ), mul_div_cancel₀ _ hν.ne'] at hamgm2
        have hC_pos : 0 < (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
            ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) := by positivity
        have hstep2 := mul_le_mul_of_nonneg_left hamgm2 hC_pos.le
        have hcancel : ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
            ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 - absAlpha α / ν) = 1 := by
          rw [← Real.rpow_add hBD, show (absAlpha α / ν - 1) + (1 - absAlpha α / ν) = 0 by ring,
            Real.rpow_zero]
        have hBD_step : ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
            ((2 * Real.pi) ^ d / δ ^ 2) = ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) := by
          rw [Real.rpow_sub hBD, Real.rpow_one, div_mul_cancel₀ _ hBD.ne']
        have hA_step : (absAlpha α) ^ (-2 * absAlpha α / μ) * (absAlpha α / ν) =
            (absAlpha α) ^ (-2 * absAlpha α / μ + 1) / ν := by
          rw [Real.rpow_add hα_pos, Real.rpow_one]; ring
        have hmatch : (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
            ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
            ((1 - absAlpha α / ν) * ((2 * Real.pi) ^ d / δ ^ 2) +
              absAlpha α / ν * (psiTheta d μ ξ) ^ ν) = L1 + L2 := by
          dsimp [L1, L2]; rw [lambda1FracDiff, lambda2FracDiff]
          calc (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
                ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
                ((1 - absAlpha α / ν) * ((2 * Real.pi) ^ d / δ ^ 2) +
                  absAlpha α / ν * (psiTheta d μ ξ) ^ ν)
              = (absAlpha α) ^ (-2 * absAlpha α / μ) * (1 - absAlpha α / ν) *
                  (((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
                    ((2 * Real.pi) ^ d / δ ^ 2)) * (alphaProdPow α μ) ^ 2 +
                ((absAlpha α) ^ (-2 * absAlpha α / μ) * (absAlpha α / ν)) *
                  ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
                  (alphaProdPow α μ) ^ 2 * (psiTheta d μ ξ) ^ ν := by ring
            _ = _ := by
                rw [hBD_step, hA_step]
                generalize hB_eq : (2 * Real.pi) ^ d = B
                have hB_ne : B ≠ 0 := hB_eq ▸ hB.ne'
                field_simp [hB_ne]
        rw [hmatch] at hstep2
        have hrew : (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
            (psiTheta d μ ξ) ^ (absAlpha α) =
            (absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
              ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
              (((2 * Real.pi) ^ d / δ ^ 2) ^ (1 - absAlpha α / ν) *
                (psiTheta d μ ξ) ^ (absAlpha α)) := by
          linear_combination ((absAlpha α) ^ (-2 * absAlpha α / μ) * (alphaProdPow α μ) ^ 2 *
            (psiTheta d μ ξ) ^ (absAlpha α)) * hcancel.symm
        exact hstep1.trans (hrew ▸ hstep2)

end CanonicalMultiplier

/-! ### Upper Bound via Cauchy–Schwarz and Optimality of Multipliers -/

section UpperBound

private lemma memLp_multiplier_mul_fracDiffSymbol {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν) (hδ : 0 < δ)
    (ha : IsOptimalFracDiffMultiplier d α μ ν δ a)
    (y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ) 2 volume := by
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hL1 : 0 < (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ :=
    mul_pos hB (lambda1FracDiff_pos hα hα_pos hαν hδ)
  refine (Lp.memLp y).of_le_mul (c := Real.sqrt ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ))
    ((ha.1.mul (measurable_fracDiffSymbol α)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable y))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hopt := ha.2 ξ
  have hfirst_nonneg : 0 ≤ ‖1 - a ξ‖ ^ 2 / (lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (lambda2FracDiff_pos hα hα_pos hαν hδ).le
      (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) _))
  have hprod_nonneg : 0 ≤ ∏ j : Fin d, |ξ j| ^ (2 * α j) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hterm2 : (∏ j : Fin d, |ξ j| ^ (2 * α j)) *
      (‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ)) ≤ 1 := by nlinarith
  have hnorm_sq : ‖a ξ * fracDiffSymbol d α ξ‖ ^ 2 ≤
      (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ := by
    rw [norm_mul, mul_pow, norm_fracDiffSymbol_sq, mul_comm (‖a ξ‖ ^ 2)]
    exact (div_le_one hL1).mp (by simpa [mul_div_assoc] using hterm2)
  exact Real.le_sqrt_of_sq_le hnorm_sq

private lemma pointwise_cauchy_schwarz_multiplier {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ)
    (ha : IsOptimalFracDiffMultiplier d α μ ν δ a)
    (ξ : EuclideanSpace ℝ (Fin d)) (u v : ℂ) :
    ‖fracDiffSymbol d α ξ‖ ^ 2 * ‖(1 - a ξ) * u + a ξ * v‖ ^ 2 ≤
      lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν * ‖u‖ ^ 2 +
        (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ * ‖v‖ ^ 2 := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hL1 : 0 < (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ :=
    mul_pos (pow_pos Real.two_pi_pos d) (lambda1FracDiff_pos hα hα_pos hαν hδ)
  have hL2_base : 0 < lambda2FracDiff d α μ ν δ := lambda2FracDiff_pos hα hα_pos hαν hδ
  rw [norm_fracDiffSymbol_sq]
  by_cases hξ0 : ξ = 0
  · subst hξ0; rw [prod_abs_rpow_eq_zero_of_zero hα_pos, zero_mul]
    have := Real.rpow_nonneg (psiTheta_nonneg d μ 0) ν; positivity
  · have hψ_pos : 0 < psiTheta d μ ξ := lt_of_le_of_ne (psiTheta_nonneg d μ ξ)
      (Ne.symm ((psiTheta_eq_zero_iff hμ_pos ξ).not.mpr hξ0))
    have hc1_pos : 0 < lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν :=
      mul_pos hL2_base (Real.rpow_pos_of_pos hψ_pos ν)
    set P := ∏ j : Fin d, |ξ j| ^ (2 * α j)
    set c1 := lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν
    set c2 := (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hopt := ha.2 ξ
    have hopt' : P * (c2 * ‖1 - a ξ‖ ^ 2 + c1 * ‖a ξ‖ ^ 2) ≤ c1 * c2 := by
      have hdiv : ‖1 - a ξ‖ ^ 2 / c1 + ‖a ξ‖ ^ 2 / c2 =
          (c2 * ‖1 - a ξ‖ ^ 2 + c1 * ‖a ξ‖ ^ 2) / (c1 * c2) := by
        field_simp [hc1_pos.ne', hL1.ne']
      rw [hdiv, ← mul_div_assoc, div_le_one (mul_pos hc1_pos hL1)] at hopt; exact hopt
    have htri : ‖(1 - a ξ) * u + a ξ * v‖ ^ 2 ≤ (‖1 - a ξ‖ * ‖u‖ + ‖a ξ‖ * ‖v‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖(1 - a ξ) * u + a ξ * v‖ ≤ ‖(1 - a ξ) * u‖ + ‖a ξ * v‖ := norm_add_le _ _
        _ = ‖1 - a ξ‖ * ‖u‖ + ‖a ξ‖ * ‖v‖ := by rw [norm_mul, norm_mul]
    have hcs : c1 * c2 * (‖1 - a ξ‖ * ‖u‖ + ‖a ξ‖ * ‖v‖) ^ 2 ≤
        (c2 * ‖1 - a ξ‖ ^ 2 + c1 * ‖a ξ‖ ^ 2) * (c1 * ‖u‖ ^ 2 + c2 * ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (c2 * ‖1 - a ξ‖ * ‖v‖ - c1 * ‖a ξ‖ * ‖u‖)]
    have hmul : c1 * c2 * (P * ‖(1 - a ξ) * u + a ξ * v‖ ^ 2) ≤
        c1 * c2 * (c1 * ‖u‖ ^ 2 + c2 * ‖v‖ ^ 2) := by
      calc c1 * c2 * (P * ‖(1 - a ξ) * u + a ξ * v‖ ^ 2)
          ≤ P * (c1 * c2 * (‖1 - a ξ‖ * ‖u‖ + ‖a ξ‖ * ‖v‖) ^ 2) := by
            have := mul_le_mul_of_nonneg_left htri hP_nonneg; nlinarith [mul_pos hc1_pos hL1]
        _ ≤ (P * (c2 * ‖1 - a ξ‖ ^ 2 + c1 * ‖a ξ‖ ^ 2)) * (c1 * ‖u‖ ^ 2 + c2 * ‖v‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hcs hP_nonneg; linarith
        _ ≤ (c1 * c2) * (c1 * ‖u‖ ^ 2 + c2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hopt' (by positivity)
    exact le_of_mul_le_mul_left hmul (mul_pos hc1_pos hL1)

private lemma methodError_fracDiffMultiplierRecoveryL2_le {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ)
    (ha : IsOptimalFracDiffMultiplier d α μ ν δ a) :
    methodError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ
      (fracDiffMultiplierRecoveryL2 d α a) ≤
    ENNReal.ofReal (optimalErrorFracDiffL2 d α μ ν δ) := by
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hL1 : 0 < (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ :=
    mul_pos hB (lambda1FracDiff_pos hα hα_pos hαν hδ)
  have hL2_base : 0 < lambda2FracDiff d α μ ν δ := lambda2FracDiff_pos hα hα_pos hαν hδ
  refine methodError_le fun x hx fx hfx y hy ↦ ?_
  obtain ⟨fx', φfx, ψfx, hfx', hφ, hψ⟩ := hx.1
  have hfx_eq : fx' = fx := HasFourierRepLp.unique hfx' hfx
  rw [← hfx_eq] at hfx hy
  have hD_norm_sq : ‖φfx‖ ^ 2 ≤ (2 * Real.pi) ^ d := by
    have hD := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    rw [one_pow, norm_opD_sq_eq hfx hφ hψ] at hD
    simpa using (inv_mul_le_iff₀ hB).mp hD
  have hmem_u := memLp_multiplier_mul_fracDiffSymbol hα hα_pos hαν hδ ha y
  set u := hmem_u.toLp (fun ξ ↦ a ξ * fracDiffSymbol d α ξ * y ξ)
  have hnorm_diff_sq :
      ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x -
        fracDiffMultiplierRecoveryL2 d α a y‖ ^ 2 ≤
      (optimalErrorFracDiffL2 d α μ ν δ) ^ 2 := by
    rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ, fracDiffMultiplierRecoveryL2_eq_of_memLp hmem_u,
      ← map_sub, norm_nonUnitaryFourierInvL2_sq, ← Lp.integral_norm_sq_eq_norm_sq (ψfx - u)]
    set z := fx' - y
    have hae_le : ∀ᵐ ξ, ‖(ψfx - u) ξ‖ ^ 2 ≤
        lambda2FracDiff d α μ ν δ * ‖φfx ξ‖ ^ 2 +
          (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ * ‖z ξ‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub ψfx u, hψ, hmem_u.coeFn_toLp, hφ, Lp.coeFn_sub fx' y] with
        ξ hsub hψξ huξ hφξ hzξ
      have h1 : (ψfx - u) ξ = fracDiffSymbol d α ξ * ((1 - a ξ) * fx' ξ + a ξ * z ξ) := by
        rw [hsub, Pi.sub_apply, hψξ, huξ, hzξ, Pi.sub_apply]; ring
      have h2 : ‖φfx ξ‖ ^ 2 = (psiTheta d μ ξ) ^ ν * ‖fx' ξ‖ ^ 2 := by
        rw [hφξ, norm_mul, mul_pow, norm_genLaplaceSymbol_sq]
      rw [h1, norm_mul, mul_pow, h2, ← mul_assoc]
      exact pointwise_cauchy_schwarz_multiplier hα hα_pos hαν hμ_pos hδ ha ξ (fx' ξ) (z ξ)
    have hint_le : ∫ ξ, ‖(ψfx - u) ξ‖ ^ 2 ≤
        lambda2FracDiff d α μ ν δ * ‖φfx‖ ^ 2 +
          (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ * ‖z‖ ^ 2 := by
      calc ∫ ξ, ‖(ψfx - u) ξ‖ ^ 2
          ≤ ∫ ξ, (lambda2FracDiff d α μ ν δ * ‖φfx ξ‖ ^ 2 +
              (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ * ‖z ξ‖ ^ 2) :=
            integral_mono_ae (integrable_norm_sq_lp (ψfx - u))
              (((integrable_norm_sq_lp φfx).const_mul _).add
                ((integrable_norm_sq_lp z).const_mul _)) hae_le
        _ = _ := by
            rw [integral_add ((integrable_norm_sq_lp φfx).const_mul _)
                ((integrable_norm_sq_lp z).const_mul _),
              integral_const_mul, integral_const_mul,
              Lp.integral_norm_sq_eq_norm_sq φfx, Lp.integral_norm_sq_eq_norm_sq z]
    calc ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖(ψfx - u) ξ‖ ^ 2
        ≤ ((2 * Real.pi) ^ d)⁻¹ *
            (lambda2FracDiff d α μ ν δ * (2 * Real.pi) ^ d +
              (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (hint_le.trans (add_le_add
            (mul_le_mul_of_nonneg_left hD_norm_sq hL2_base.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hL1.le)))
            (by positivity)
      _ = (optimalErrorFracDiffL2 d α μ ν δ) ^ 2 := by
          rw [← lambda2_add_lambda1_mul_sq_eq hα_pos hαν hδ]; field_simp [hB.ne']
  have hE : 0 ≤ optimalErrorFracDiffL2 d α μ ν δ := (optimalErrorFracDiffL2_pos hα hα_pos hδ).le
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hE).mp hnorm_diff_sq)

/-- **Theorem 3(a)**: Exact optimal $L^2$ recovery error for the fractional derivative $D^\alpha$
from noisy Fourier data with generalized Laplace constraint $\|\Lambda_\mu^{\nu/2} x\|_{L^2} \le 1$.
-/
theorem optimalRecoveryError_fracDiff_L2_eq {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ =
      ENNReal.ofReal (optimalErrorFracDiffL2 d α μ ν δ) := by
  refine le_antisymm ?_ (optimalRecoveryError_fracDiff_L2_ge hα hα_pos hαν hμ_pos hδ)
  have hcan := isOptimalFracDiffMultiplier_canonical hα hα_pos hαν hμ_pos hδ
  exact (iInf_le _ (fracDiffMultiplierRecoveryL2 d α (canonicalFracDiffMultiplier d α μ ν δ))).trans
    (methodError_fracDiffMultiplierRecoveryL2_le hα hα_pos hαν hμ_pos hδ hcan)

/-- **Theorem 3(b)**: Every measurable multiplier $a$ satisfying `IsOptimalFracDiffMultiplier`
defines an optimal $L^2$ recovery method for $D^\alpha$. -/
theorem methodError_fracDiffMultiplierRecoveryL2_eq {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ)
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (ha : IsOptimalFracDiffMultiplier d α μ ν δ a) :
    methodError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ
      (fracDiffMultiplierRecoveryL2 d α a) =
    optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ := by
  refine le_antisymm ?_ (iInf_le _ _)
  rw [optimalRecoveryError_fracDiff_L2_eq hα hα_pos hαν hμ_pos hδ]
  exact methodError_fracDiffMultiplierRecoveryL2_le hα hα_pos hαν hμ_pos hδ ha

end UpperBound

/-! ### Sharp Gagliardo–Nirenberg-Type Inequality and Combined Theorem 3 -/

section SharpInequalityAndTheorem3

private lemma admissiblePoint_smul_real {d : ℕ} {f u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ}
    {fx φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx) (hφ : ∀ᵐ ξ, φfx ξ = f ξ * fx ξ)
    (hψ : ∀ᵐ ξ, ψfx ξ = u ξ * fx ξ) (r : ℝ) :
    HasFourierRepLp 2 ((r : ℂ) • x) ((r : ℂ) • fx) ∧
      (∀ᵐ ξ, ((r : ℂ) • φfx) ξ = f ξ * ((r : ℂ) • fx) ξ) ∧
      (∀ᵐ ξ, ((r : ℂ) • ψfx) ξ = u ξ * ((r : ℂ) • fx) ξ) := by
  refine ⟨?_, ?_, ?_⟩
  · change nonUnitaryFourierTD d ((r : ℂ) • x) = Lp.toTemperedDistribution ((r : ℂ) • fx)
    rw [map_smul, hfx]; ext ω
    rw [smul_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (r : ℂ) fx] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul]; ring
  · filter_upwards [Lp.coeFn_smul (r : ℂ) φfx, Lp.coeFn_smul (r : ℂ) fx, hφ] with ξ h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring
  · filter_upwards [Lp.coeFn_smul (r : ℂ) ψfx, Lp.coeFn_smul (r : ℂ) fx, hψ] with ξ h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring

private lemma norm_opLambda_smul_of_pos {d : ℕ} {f u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : AdmissiblePoint f u 2 x)
    {r : ℝ} (hr : 0 < r) : ‖opLambda f u 2 ((r : ℂ) • x)‖ = r * ‖opLambda f u 2 x‖ := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  obtain ⟨h1, h2, h3⟩ := admissiblePoint_smul_real hfx hφ hψ r
  rw [opLambda_eq_of_hasFourierRepLp h1 h2 h3, opLambda_eq_of_hasFourierRepLp hfx hφ hψ,
    map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma norm_opD_smul_of_pos {d : ℕ} {f u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : AdmissiblePoint f u 2 x)
    {r : ℝ} (hr : 0 < r) : ‖opD f u 2 ((r : ℂ) • x)‖ = r * ‖opD f u 2 x‖ := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  obtain ⟨h1, h2, h3⟩ := admissiblePoint_smul_real hfx hφ hψ r
  rw [opD_eq_of_hasFourierRepLp h1 h2 h3, opD_eq_of_hasFourierRepLp hfx hφ hψ,
    map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- **Theorem 3(d) (inequality)**: Sharp multiplicative inequality bounding $\|D^\alpha x\|_{L^2}$
by $\|Fx\|_{L^2}^{1 - |\alpha|/\nu} \|\Lambda_\mu^{\nu/2} x\|_{L^2}^{|\alpha|/\nu}$. -/
theorem norm_opLambda_fracDiff_le {d : ℕ} {α : Fin d → ℝ} {μ ν : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ)
    {x : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ}
    (hx : AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x)
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx) :
    ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤
      sharpConstFracDiffL2 d α μ ν *
        ‖fx‖ ^ (1 - absAlpha α / ν) *
        ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν) := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  by_cases hfx0 : ‖fx‖ = 0
  · obtain ⟨fx', φfx, ψfx, hfx', hφ, hψ⟩ := id hx
    have hfx_eq := HasFourierRepLp.unique hfx' hfx
    have hfx_zero : fx' = 0 := norm_eq_zero.mp (hfx_eq ▸ hfx0)
    have hψ_zero : ψfx = 0 := by
      apply Lp.ext
      filter_upwards [hψ, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with
        ξ h1 h2
      rw [h1, hfx_zero, h2]; simp
    rw [opLambda_eq_of_hasFourierRepLp hfx' hφ hψ, hψ_zero, map_zero, norm_zero]
    have hC := (sharpConstFracDiffL2_pos (μ := μ) (ν := ν) hα hα_pos).le
    have h1 := Real.rpow_nonneg (norm_nonneg fx) (1 - absAlpha α / ν)
    have h2 := Real.rpow_nonneg
      (norm_nonneg (opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x)) (absAlpha α / ν)
    positivity
  · have hfx_pos : 0 < ‖fx‖ := lt_of_le_of_ne (norm_nonneg fx) (Ne.symm hfx0)
    have h_eps : ∀ ε : ℝ, 0 < ε →
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤
          sharpConstFracDiffL2 d α μ ν * ‖fx‖ ^ (1 - absAlpha α / ν) *
            (‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ + ε) ^ (absAlpha α / ν) := by
      intro ε hε
      set A := ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ + ε
      have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      set x' := ((A⁻¹ : ℝ) : ℂ) • x
      obtain ⟨fx', φfx, ψfx, hfx', hφ, hψ⟩ := id hx
      have hfx_eq := HasFourierRepLp.unique hfx' hfx
      subst fx'
      obtain ⟨hfx_smul, hφ_smul, hψ_smul⟩ := admissiblePoint_smul_real hfx hφ hψ A⁻¹
      have hD_x' : ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x'‖ ≤ 1 := by
        rw [norm_opD_smul_of_pos hx (inv_pos.mpr hA_pos)]
        exact (inv_mul_le_iff₀ hA_pos).mpr (by dsimp [A]; linarith)
      set δ₀ := ‖((A⁻¹ : ℝ) : ℂ) • fx‖
      have hδ₀_eq : δ₀ = A⁻¹ * ‖fx‖ := by
        change ‖((A⁻¹ : ℝ) : ℂ) • fx‖ = A⁻¹ * ‖fx‖
        rw [norm_smul (α := ℂ) ((A⁻¹ : ℝ) : ℂ) fx, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le)]
      have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_eq]; positivity
      have hopt := norm_opLambda_le_optimalRecoveryError
        ⟨⟨_, _, _, hfx_smul, hφ_smul, hψ_smul⟩, hD_x'⟩ hfx_smul (le_refl δ₀)
      rw [optimalRecoveryError_fracDiff_L2_eq hα hα_pos hαν hμ_pos hδ₀_pos,
        ENNReal.ofReal_le_ofReal_iff (optimalErrorFracDiffL2_pos hα hα_pos hδ₀_pos).le,
        norm_opLambda_smul_of_pos hx (inv_pos.mpr hA_pos),
        optimalErrorFracDiffL2_eq_sharpConst_mul α μ ν δ₀ hδ₀_pos, hδ₀_eq,
        Real.mul_rpow (inv_nonneg.mpr hA_pos.le) (norm_nonneg fx),
        Real.inv_rpow hA_pos.le, ← Real.rpow_neg hA_pos.le] at hopt
      have hmul := mul_le_mul_of_nonneg_left hopt hA_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at hmul
      calc ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖
          ≤ sharpConstFracDiffL2 d α μ ν * ‖fx‖ ^ (1 - absAlpha α / ν) *
              (A * A ^ (-(1 - absAlpha α / ν))) := by linarith
        _ = sharpConstFracDiffL2 d α μ ν * ‖fx‖ ^ (1 - absAlpha α / ν) * A ^ (absAlpha α / ν) := by
            rw [← Real.rpow_one_add' hA_pos.le (by have := div_pos hα_pos hν; linarith)]
            congr 2; ring
    have hlin : Tendsto (fun ε : ℝ ↦ ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ + ε)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖) := by
      have h' := Tendsto.add
        (tendsto_const_nhds (x := ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖))
        (Tendsto.mono_left (continuous_id.continuousAt (x := (0 : ℝ))).tendsto
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      simpa using h'
    have htend := (tendsto_const_nhds
        (x := sharpConstFracDiffL2 d α μ ν * ‖fx‖ ^ (1 - absAlpha α / ν))).mul
      ((Real.continuous_rpow_const (div_nonneg hα_pos.le hν.le)).continuousAt.tendsto.comp hlin)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ h_eps ε hε)

/-- **Theorem 3(d) (sharpness)**: No constant strictly smaller than `sharpConstFracDiffL2`
can satisfy the multiplicative inequality for all admissible points. -/
theorem sharpConstFracDiffL2_le_of_bound {d : ℕ} {α : Fin d → ℝ} {μ ν : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) {C : ℝ}
    (hC : ∀ x, AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x →
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx →
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤
          C * ‖fx‖ ^ (1 - absAlpha α / ν) *
            ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν)) :
    sharpConstFracDiffL2 d α μ ν ≤ C := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  have hC'_nonneg : 0 ≤ max C 0 := le_max_right C 0
  have hsup := supremum_lower_bound_fracDiff_L2 hα hα_pos hαν hμ_pos zero_lt_one
    hC'_nonneg fun x hx fx hfx hfx1 ↦ ?_
  · rw [optimalErrorFracDiffL2_eq_sharpConst_mul α μ ν 1 zero_lt_one,
      Real.one_rpow, mul_one] at hsup
    by_contra! hC_lt
    exact not_lt_of_ge hsup (max_lt hC_lt (sharpConstFracDiffL2_pos hα hα_pos))
  · have h1 : ‖fx‖ ^ (1 - absAlpha α / ν) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hfx1 (sub_nonneg.mpr ((div_le_one hν).mpr hαν.le))
    have h2 : ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hx.2 (div_nonneg hα_pos.le hν.le)
    have hprod_nonneg : 0 ≤ ‖fx‖ ^ (1 - absAlpha α / ν) *
        ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν) := by
      positivity
    have hprod_le : ‖fx‖ ^ (1 - absAlpha α / ν) *
        ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _)).trans (by linarith)
    calc ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖
        ≤ C * (‖fx‖ ^ (1 - absAlpha α / ν) *
            ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν)) := by
          linarith [hC x hx.1 fx hfx]
      _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left C 0) hprod_nonneg
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hprod_le hC'_nonneg
      _ = max C 0 := mul_one _

/-- **Theorem 3** (Osipenko, `arXiv:2404.03917`): Complete characterization of $L^2$ optimal
recovery of the fractional derivative $D^\alpha$ under generalized Laplace constraint
$\|\Lambda_\mu^{\nu/2} x\|_{L^2} \le 1$, including exact recovery error, optimality of all
admissible Fourier multipliers, existence via the canonical multiplier, and the sharp
multiplicative inequality with sharpness of its constant (generalizing $2\nu \ge \mu > 0$ in the
paper to all $\mu > 0$). -/
theorem theorem_3_fracDiff_L2 {d : ℕ} {α : Fin d → ℝ} {μ ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν)
    (hμ_pos : 0 < μ) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ =
      ENNReal.ofReal (optimalErrorFracDiffL2 d α μ ν δ) ∧
    (∀ a, IsOptimalFracDiffMultiplier d α μ ν δ a →
      methodError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ
        (fracDiffMultiplierRecoveryL2 d α a) =
      optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 δ) ∧
    IsOptimalFracDiffMultiplier d α μ ν δ (canonicalFracDiffMultiplier d α μ ν δ) ∧
    (∀ x, AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x →
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx →
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤
          sharpConstFracDiffL2 d α μ ν *
            ‖fx‖ ^ (1 - absAlpha α / ν) *
            ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν)) ∧
    (∀ C : ℝ,
      (∀ x, AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x →
        ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          HasFourierRepLp 2 x fx →
          ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ≤
            C * ‖fx‖ ^ (1 - absAlpha α / ν) *
              ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν)) →
      sharpConstFracDiffL2 d α μ ν ≤ C) :=
  ⟨optimalRecoveryError_fracDiff_L2_eq hα hα_pos hαν hμ_pos hδ,
    fun _ ha ↦ methodError_fracDiffMultiplierRecoveryL2_eq hα hα_pos hαν hμ_pos hδ ha,
    isOptimalFracDiffMultiplier_canonical hα hα_pos hαν hμ_pos hδ,
    fun _ hx _ hfx ↦ norm_opLambda_fracDiff_le hα hα_pos hαν hμ_pos hx hfx,
    fun _ hC ↦ sharpConstFracDiffL2_le_of_bound hα hα_pos hαν hμ_pos hC⟩

end SharpInequalityAndTheorem3

/-! ### Corollary 4: Hilbert–Sobolev Specialization ($\mu = 2\nu$) -/

section Corollary4

/-- Hilbert–Sobolev norm decomposition $\|\Lambda_{2\nu}^{\nu/2} x\|_{L^2}^2 =
\sum_{j=1}^d \|D^{\nu e_j} x\|_{L^2}^2$ for $\nu > 0$ and admissible $x$. -/
theorem norm_opLambda_genLaplace_two_mul_sq_eq_sum {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ}
    (hx : AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) u 2 x) :
    ‖opD (genLaplaceSymbol d (2 * ν) ν) u 2 x‖ ^ 2 =
      ∑ j : Fin d,
        ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
          (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2 := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  have hmem_j : ∀ j : Fin d,
      MemLp (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) 2 volume := by
    intro j
    refine (Lp.memLp φfx).of_le_mul (c := 1)
      ((measurable_fracDiffSymbol _).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx)) ?_
    filter_upwards [hφ] with ξ hφξ
    rw [one_mul, hφξ, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsq_le : ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ‖ ^ 2 ≤
        ‖genLaplaceSymbol d (2 * ν) ν ξ‖ ^ 2 := by
      rw [norm_genLaplaceSymbol_sq, ← sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hν ξ]
      exact Finset.single_le_sum
        (f := fun i ↦ ‖fracDiffSymbol d (fun k ↦ if k = i then ν else 0) ξ‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  rw [norm_opD_sq_eq hfx hφ hψ, ← Lp.integral_norm_sq_eq_norm_sq φfx]
  have hint_sum : ∀ s : Finset (Fin d),
      (∫ ξ, ∑ j ∈ s,
        ‖(hmem_j j).toLp
          (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) ξ‖ ^ 2) =
      ∑ j ∈ s, ∫ ξ,
        ‖(hmem_j j).toLp
          (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) ξ‖ ^ 2 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_int : Integrable (fun ξ ↦ ∑ j ∈ s,
          ‖(hmem_j j).toLp
            (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) ξ‖ ^ 2)
          volume := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          simp only [Finset.sum_insert hb]
          exact (integrable_norm_sq_lp _).add iht
      rw [integral_add (integrable_norm_sq_lp _) hsum_int, ih]
  have hsum_rhs : (∑ j : Fin d,
      ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
        (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) =
      ((2 * Real.pi) ^ d)⁻¹ *
        ∫ ξ, ∑ j : Fin d,
          ‖(hmem_j j).toLp
            (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) ξ‖ ^ 2 := by
    rw [hint_sum Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_opLambda_sq_eq hfx hφ (hmem_j j).coeFn_toLp, Lp.integral_norm_sq_eq_norm_sq]
  rw [hsum_rhs]; congr 1
  refine integral_congr_ae ?_
  have hall_ae : ∀ᵐ ξ, ∀ j : Fin d,
      (hmem_j j).toLp
        (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) ξ =
      fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ :=
    ae_all_iff.mpr fun j ↦ (hmem_j j).coeFn_toLp
  filter_upwards [hφ, hall_ae] with ξ hφξ hjξ
  rw [hφξ, norm_mul, mul_pow, norm_genLaplaceSymbol_sq,
    ← sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hν ξ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hjξ j, norm_mul, mul_pow]

/-- Specialization of `lambda1FracDiff` to $\mu = 2\nu$ in Corollary 4
(`main.tex` lines 702–704). -/
theorem lambda1FracDiff_two_mul_eq {d : ℕ} {α : Fin d → ℝ} {ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hν : 0 < ν) (hδ : 0 < δ) :
    lambda1FracDiff d α (2 * ν) ν δ =
      1 / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
        ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by
  have hpi : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hP : (alphaProdPow α (2 * ν)) ^ 2 =
      ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by
    rw [alphaProdPow_sq_eq hα (2 * ν)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; field_simp [hν.ne']
  have hexp : -2 * absAlpha α / (2 * ν) = -(absAlpha α / ν) := by field_simp [hν.ne']
  have hmul : (absAlpha α) ^ (-(absAlpha α / ν)) *
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) =
      ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν) := by
    rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le,
      ← Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (by positivity)]
    congr 1; field_simp [hα_pos.ne', hδ.ne']
  rw [lambda1FracDiff_def, hexp, hP]
  calc
    (absAlpha α) ^ (-(absAlpha α / ν)) / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν)
      = 1 / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
          ((absAlpha α) ^ (-(absAlpha α / ν)) *
            ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν)) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by ring
    _ = 1 / (2 * Real.pi) ^ d * (1 - absAlpha α / ν) *
          ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by rw [hmul]

/-- Specialization of `lambda2FracDiff` to $\mu = 2\nu$ in Corollary 4 (correcting the
extraneous factor of $|\alpha|$ printed on `main.tex` line 705). -/
theorem lambda2FracDiff_two_mul_eq {d : ℕ} {α : Fin d → ℝ} {ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hν : 0 < ν) (hδ : 0 < δ) :
    lambda2FracDiff d α (2 * ν) ν δ =
      1 / ν * ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν - 1) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by
  have hpi : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hP : (alphaProdPow α (2 * ν)) ^ 2 =
      ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by
    rw [alphaProdPow_sq_eq hα (2 * ν)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; field_simp [hν.ne']
  have hexp : -2 * absAlpha α / (2 * ν) + 1 = -(absAlpha α / ν - 1) := by field_simp [hν.ne']; ring
  have hmul : (absAlpha α) ^ (-(absAlpha α / ν - 1)) *
      ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) =
      ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν - 1) := by
    rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le,
      ← Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (by positivity)]
    congr 1; field_simp [hα_pos.ne', hδ.ne']
  rw [lambda2FracDiff_def, hexp, hP]
  calc
    (absAlpha α) ^ (-(absAlpha α / ν - 1)) / ν *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν)
      = 1 / ν * ((absAlpha α) ^ (-(absAlpha α / ν - 1)) *
          ((2 * Real.pi) ^ d / δ ^ 2) ^ (absAlpha α / ν - 1)) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by ring
    _ = 1 / ν * ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν - 1) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν) := by rw [hmul]

/-- **Corollary 4** (Osipenko, `arXiv:2404.03917`): Specialization of $L^2$ optimal recovery of
$D^\alpha$ to $\mu = 2\nu$, expressing the Sobolev constraint norm via the coordinate
derivatives $D^{\nu e_j} x$ (with `IsOptimalFracDiffMultiplier` evaluated at $\mu = 2\nu$,
repairing both the printed $\psi_\theta^\eta(\xi)$ weight on `main.tex` line 697 and the
extraneous factor of $|\alpha|$ in $\lambda_2$ on `main.tex` line 705). -/
theorem corollary_4_fracDiff_L2_even {d : ℕ} {α : Fin d → ℝ} {ν δ : ℝ}
    (hα : ∀ j, 0 ≤ α j) (hα_pos : 0 < absAlpha α) (hαν : absAlpha α < ν) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 δ =
      ENNReal.ofReal
        ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - absAlpha α / ν) *
          (absAlpha α) ^ (-absAlpha α / (2 * ν)) * alphaProdPow α (2 * ν)) ∧
    (∀ a, IsOptimalFracDiffMultiplier d α (2 * ν) ν δ a →
      methodError (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 δ
        (fracDiffMultiplierRecoveryL2 d α a) =
      optimalRecoveryError (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 δ) ∧
    IsOptimalFracDiffMultiplier d α (2 * ν) ν δ (canonicalFracDiffMultiplier d α (2 * ν) ν δ) ∧
    (∀ x, AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x →
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx →
        ‖opLambda (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x‖ ≤
          sharpConstFracDiffL2 d α (2 * ν) ν *
            ‖fx‖ ^ (1 - absAlpha α / ν) *
            (∑ j : Fin d,
              ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
                (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
              (absAlpha α / (2 * ν))) ∧
    (∀ C : ℝ,
      (∀ x, AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x →
        ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          HasFourierRepLp 2 x fx →
          ‖opLambda (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x‖ ≤
            C * ‖fx‖ ^ (1 - absAlpha α / ν) *
              (∑ j : Fin d,
                ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
                  (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
                (absAlpha α / (2 * ν))) →
      sharpConstFracDiffL2 d α (2 * ν) ν ≤ C) := by
  have hν : 0 < ν := lt_trans hα_pos hαν
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    theorem_3_fracDiff_L2 hα hα_pos hαν (mul_pos two_pos hν) hδ
  have hD_pow : ∀ x, AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x →
      ‖opD (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x‖ ^ (absAlpha α / ν) =
        (∑ j : Fin d,
          ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
            (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
          (absAlpha α / (2 * ν)) := by
    intro x hx
    rw [← norm_opLambda_genLaplace_two_mul_sq_eq_sum hν hx,
      ← Real.rpow_natCast (‖opD (genLaplaceSymbol d (2 * ν) ν) (fracDiffSymbol d α) 2 x‖) 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    congr 1; field_simp [hν.ne']
  refine ⟨h1, h2, h3, fun x hx fx hfx ↦ ?_, fun C hC ↦ h5 C fun x hx fx hfx ↦ ?_⟩
  · rw [← hD_pow x hx]; exact h4 x hx fx hfx
  · rw [hD_pow x hx]; exact hC x hx fx hfx

end Corollary4

end Papers.arxiv_2404_03917

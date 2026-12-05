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
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Optimal Recovery of Generalized Laplace Operators in $L^2(\mathbb{R}^d)$

Formalization of Theorem 2 and Corollary 2 from Section 3 of
K. Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*
(`arXiv:2404.03917`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Optimal recovery error and optimal multiplier family**:
   `lambda1GenLaplace`, `lambda2GenLaplace`, `optimalErrorGenLaplaceL2`, `sharpConstGenLaplaceL2`,
   `IsOptimalGenLaplaceMultiplier`, `canonicalGenLaplaceMultiplier`, `freqMultiplierRecoveryL2`,
   `optimalRecoveryError_genLaplace_L2`, `methodError_freqMultiplierRecoveryL2_eq`,
   `isOptimalGenLaplaceMultiplier_canonical`.
2. **Sharp Carlson/Kolmogorov-type inequality (`\eqref{Sl2}`)**:
   `norm_opLambda_genLaplace_le`, `sharpConstGenLaplaceL2_optimal`, and
   `theorem_2_generalizedLaplace_L2`.
3. **Specialization to even-order generalized Laplacians $\mu = 2\nu$**:
   `norm_opD_genLaplace_two_mul_sq_eq_sum`, `norm_opLambda_genLaplace_le_sum_partial`, and
   `corollary_2_generalizedLaplace_L2_even`.

## Main declarations

- `Papers.arxiv_2404_03917.lambda1GenLaplace`, `Papers.arxiv_2404_03917.lambda2GenLaplace`,
  `Papers.arxiv_2404_03917.optimalErrorGenLaplaceL2`,
  `Papers.arxiv_2404_03917.sharpConstGenLaplaceL2`,
  `Papers.arxiv_2404_03917.IsOptimalGenLaplaceMultiplier`,
  `Papers.arxiv_2404_03917.canonicalGenLaplaceMultiplier`,
  `Papers.arxiv_2404_03917.freqMultiplierRecoveryL2`,
  `Papers.arxiv_2404_03917.optimalRecoveryError_genLaplace_L2`,
  `Papers.arxiv_2404_03917.methodError_freqMultiplierRecoveryL2_eq`,
  `Papers.arxiv_2404_03917.isOptimalGenLaplaceMultiplier_canonical`,
  `Papers.arxiv_2404_03917.norm_opLambda_genLaplace_le`,
  `Papers.arxiv_2404_03917.sharpConstGenLaplaceL2_optimal`,
  `Papers.arxiv_2404_03917.theorem_2_generalizedLaplace_L2`,
  `Papers.arxiv_2404_03917.norm_opD_genLaplace_two_mul_sq_eq_sum`,
  `Papers.arxiv_2404_03917.norm_opLambda_genLaplace_le_sum_partial`,
  `Papers.arxiv_2404_03917.corollary_2_generalizedLaplace_L2_even`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 3, lines 262–427):
  `lambda1GenLaplace`, `lambda2GenLaplace`, `optimalErrorGenLaplaceL2`, `sharpConstGenLaplaceL2`,
  `IsOptimalGenLaplaceMultiplier`, `canonicalGenLaplaceMultiplier`, `freqMultiplierRecoveryL2`,
  `theorem_2_generalizedLaplace_L2`.
- `main.tex` (`arXiv:2404.03917`, Section 3, lines 433–479):
  `norm_opD_genLaplace_two_mul_sq_eq_sum`, `norm_opLambda_genLaplace_le_sum_partial`,
  `corollary_2_generalizedLaplace_L2_even`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Parameters, Optimal Multipliers, and Recovery Methods -/

section Definitions

/-- Lagrange multiplier parameter $\lambda_1$ in the optimal $L^2$ recovery of
$\Lambda_\theta^{\eta/2}$ from $\Lambda_\mu^{\nu/2}$. -/
@[expose] noncomputable def lambda1GenLaplace (d : ℕ) (θ η μ ν δ : ℝ) : ℝ :=
  (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) / (2 * Real.pi) ^ d * (1 - η / ν) *
    ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν)

/-- Lagrange multiplier parameter $\lambda_2$ in the optimal $L^2$ recovery of
$\Lambda_\theta^{\eta/2}$ from $\Lambda_\mu^{\nu/2}$. -/
@[expose] noncomputable def lambda2GenLaplace (d : ℕ) (θ η μ ν δ : ℝ) : ℝ :=
  (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * (η / ν) *
    ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν - 1)

/-- Exact optimal recovery error
$E_2(\Lambda_\theta^{\eta/2}, \Lambda_\mu^{\nu/2}) =
d^{\eta(1/\theta - 1/\mu)} (\delta / (2\pi)^{d/2})^{1 - \eta/\nu}$. -/
@[expose] noncomputable def optimalErrorGenLaplaceL2 (d : ℕ) (θ η μ ν δ : ℝ) : ℝ :=
  (d : ℝ) ^ (η * (1 / θ - 1 / μ)) * (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - η / ν)

/-- Sharp constant
$K = d^{\eta(1/\theta - 1/\mu)} / (2\pi)^{d(1 - \eta/\nu)/2}$
in the Carlson/Kolmogorov-type inequality for generalized Laplacians in $L^2(\mathbb{R}^d)$. -/
@[expose] noncomputable def sharpConstGenLaplaceL2 (d : ℕ) (θ η μ ν : ℝ) : ℝ :=
  (d : ℝ) ^ (η * (1 / θ - 1 / μ)) / (2 * Real.pi) ^ ((d : ℝ) * (1 - η / ν) / 2)

/-- Admissibility condition on a measurable frequency multiplier $a : \mathbb{R}^d \to \mathbb{C}$
characterizing optimal $L^2$ recovery methods:
$\psi_\theta^\eta(\xi)\bigl(|1 - a(\xi)|^2 / (\lambda_2 \psi_\mu^\nu(\xi)) +
|a(\xi)|^2 / ((2\pi)^d \lambda_1)\bigr) \le 1$. -/
@[expose] def IsOptimalGenLaplaceMultiplier (d : ℕ) (θ η μ ν δ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Measurable a ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
    (psiTheta d θ ξ) ^ η *
      (‖1 - a ξ‖ ^ 2 / (lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) +
       ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ)) ≤ 1

/-- Canonical real-valued optimal frequency multiplier
$a(\xi) = (2\pi)^d \lambda_1 / ((2\pi)^d \lambda_1 + \lambda_2 \psi_\mu^\nu(\xi))$. -/
@[expose] noncomputable def canonicalGenLaplaceMultiplier (d : ℕ) (θ η μ ν δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) /
    ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ +
      lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) : ℝ)

/-- Frequency-multiplier recovery method $m(y) = F^{-1}(a \cdot \psi \cdot y)$ on
$L^2(\mathbb{R}^d)$, extended by `0` when $a \cdot \psi \cdot y \notin L^2(\mathbb{R}^d)$. -/
noncomputable def freqMultiplierRecoveryL2 (d : ℕ)
    (ψ a : EuclideanSpace ℝ (Fin d) → ℂ)
    (y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : MemLp (fun ξ ↦ a ξ * ψ ξ * y ξ) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    nonUnitaryFourierInvL2 d (h.toLp _)
  else 0

@[simp]
theorem isOptimalGenLaplaceMultiplier_iff {d : ℕ} {θ η μ ν δ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsOptimalGenLaplaceMultiplier d θ η μ ν δ a ↔
      Measurable a ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
        (psiTheta d θ ξ) ^ η *
          (‖1 - a ξ‖ ^ 2 / (lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) +
           ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ)) ≤ 1 := Iff.rfl

/-- Unfolding `freqMultiplierRecoveryL2` when $a \cdot \psi \cdot y \in L^2(\mathbb{R}^d)$. -/
theorem freqMultiplierRecoveryL2_eq_of_memLp {d : ℕ}
    {ψ a : EuclideanSpace ℝ (Fin d) → ℂ}
    {y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : MemLp (fun ξ ↦ a ξ * ψ ξ * y ξ) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqMultiplierRecoveryL2 d ψ a y = nonUnitaryFourierInvL2 d (h.toLp _) := by
  classical simp [freqMultiplierRecoveryL2, h]

/-- Positivity of `lambda1GenLaplace`. -/
theorem lambda1GenLaplace_pos {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hδ : 0 < δ) : 0 < lambda1GenLaplace d θ η μ ν δ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hd _) (pow_pos Real.two_pi_pos d))
    (sub_pos.mpr ((div_lt_one (hη.trans hην)).mpr hην)))
    (Real.rpow_pos_of_pos (div_pos (pow_pos Real.two_pi_pos d) (sq_pos_of_pos hδ)) _)

/-- Positivity of `lambda2GenLaplace`. -/
theorem lambda2GenLaplace_pos {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hδ : 0 < δ) : 0 < lambda2GenLaplace d θ η μ ν δ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hd _) (div_pos hη (hη.trans hην)))
    (Real.rpow_pos_of_pos (div_pos (pow_pos Real.two_pi_pos d) (sq_pos_of_pos hδ)) _)

/-- Positivity of `optimalErrorGenLaplaceL2`. -/
theorem optimalErrorGenLaplaceL2_pos {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ} (hδ : 0 < δ) :
    0 < optimalErrorGenLaplaceL2 d θ η μ ν δ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_pos (Real.rpow_pos_of_pos hd _)
    (Real.rpow_pos_of_pos (div_pos hδ (Real.rpow_pos_of_pos Real.two_pi_pos _)) _)

/-- Positivity of `sharpConstGenLaplaceL2`. -/
theorem sharpConstGenLaplaceL2_pos {d : ℕ} [NeZero d] {θ η μ ν : ℝ} :
    0 < sharpConstGenLaplaceL2 d θ η μ ν := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact div_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos Real.two_pi_pos _)

end Definitions

/-! ### Private Algebraic, Measure-Theoretic, and Pointwise Helpers -/

section Helpers

private lemma psiTheta_eq (d : ℕ) (θ : ℝ) :
    psiTheta d θ = fun ξ ↦ (∑ j : Fin d, |ξ j| ^ θ) ^ (2 / θ) := rfl

private lemma fracDiffSymbol_eq (d : ℕ) (α : Fin d → ℝ) :
    fracDiffSymbol d α = fun ξ ↦ ∏ j : Fin d, (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ) := rfl

private lemma rpow_sq_real {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma norm_genLaplaceSymbol_sq (d : ℕ) (θ η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖genLaplaceSymbol d θ η ξ‖ ^ 2 = (psiTheta d θ ξ) ^ η := by
  rw [norm_genLaplaceSymbol, rpow_sq_real (psiTheta_nonneg d θ ξ), mul_div_cancel₀ _ two_ne_zero]

private lemma lambda_comb_eq_optimalError_sq {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hδ : 0 < δ) :
    lambda2GenLaplace d θ η μ ν δ + lambda1GenLaplace d θ η μ ν δ * δ ^ 2 =
      (optimalErrorGenLaplaceL2 d θ η μ ν δ) ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hδ2 : (0 : ℝ) < δ ^ 2 := sq_pos_of_pos hδ
  have hq : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hpi hδ2
  have hl1 : lambda1GenLaplace d θ η μ ν δ * δ ^ 2 =
      (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * (1 - η / ν) *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν - 1) := by
    rw [lambda1GenLaplace, Real.rpow_sub hq, Real.rpow_one]; field_simp [hpi.ne', hδ2.ne']
  set B : ℝ := δ / (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hB : 0 ≤ B := div_nonneg hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _)
  have hbase : B ^ (2 : ℝ) = ((2 * Real.pi) ^ d / δ ^ 2) ^ (-1 : ℝ) := by
    rw [Real.rpow_two, div_pow, rpow_sq_real Real.two_pi_pos.le,
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, Real.rpow_neg_one, inv_div]
  calc
    lambda2GenLaplace d θ η μ ν δ + lambda1GenLaplace d θ η μ ν δ * δ ^ 2
        = (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν - 1) := by
          rw [lambda2GenLaplace, hl1]; ring
    _ = (d : ℝ) ^ (2 * (η * (1 / θ - 1 / μ))) *
          (((2 * Real.pi) ^ d / δ ^ 2) ^ (-1 : ℝ)) ^ (1 - η / ν) := by
          rw [← Real.rpow_mul hq.le]; congr 1 <;> [congr 1; congr 1] <;> ring
    _ = (optimalErrorGenLaplaceL2 d θ η μ ν δ) ^ 2 := by
          rw [← hbase, ← Real.rpow_mul hB, ← rpow_sq_real hd.le, ← rpow_sq_real hB, ← mul_pow]; rfl

private lemma optimalError_eq_sharpConst_mul {d : ℕ} {θ η μ ν δ : ℝ} (hδ : 0 < δ) :
    optimalErrorGenLaplaceL2 d θ η μ ν δ =
      sharpConstGenLaplaceL2 d θ η μ ν * δ ^ (1 - η / ν) := by
  rw [optimalErrorGenLaplaceL2, sharpConstGenLaplaceL2,
    Real.div_rpow hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _),
    ← Real.rpow_mul Real.two_pi_pos.le,
    show (d : ℝ) / 2 * (1 - η / ν) = (d : ℝ) * (1 - η / ν) / 2 by ring]
  ring

private lemma measurable_psiTheta (d : ℕ) (θ : ℝ) : Measurable (psiTheta d θ) := by
  rw [psiTheta_eq]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).measurable.pow_const
      _).pow_const _

private lemma measurable_genLaplaceSymbol (d : ℕ) (θ η : ℝ) :
    Measurable (genLaplaceSymbol d θ η) :=
  Complex.measurable_ofReal.comp ((measurable_psiTheta d θ).pow_const _)

private lemma measurable_fracDiffSymbol (d : ℕ) (α : Fin d → ℝ) :
    Measurable (fracDiffSymbol d α) := by
  rw [fracDiffSymbol_eq]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_const.mul (Complex.measurable_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)).pow_const _

private lemma integrable_norm_sq_of_memLp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) volume := by
  simpa using memLp_one_iff_integrable.mp (hf.norm_rpow two_ne_zero ENNReal.coe_ne_top)

private lemma norm_sq_Lp_two_eq_integral {d : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖g‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 ∂volume := by
  have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) (f := g)
    two_ne_zero ENNReal.coe_ne_top (Lp.aestronglyMeasurable g)
  simp only [ENNReal.toReal_ofNat, one_div] at heq
  rw [Lp.norm_def, heq, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_of_memLp (Lp.memLp g)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; exact ENNReal.rpow_natCast _ 2

private lemma integral_finset_sum_real {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ ξ, (∑ i ∈ s, f i ξ) ∂volume = ∑ i ∈ s, ∫ ξ, f i ξ ∂volume := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) volume) →
      Integrable (fun ξ ↦ ∑ i ∈ t, f i ξ) volume := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert b t hb iht =>
        intro ht; simp_rw [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_add_mul_sq_le {a b u v : ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ‖a * u + b * v‖ ^ 2 ≤ (‖a‖ ^ 2 / A + ‖b‖ ^ 2 / B) * (A * ‖u‖ ^ 2 + B * ‖v‖ ^ 2) := by
  have hsq : ‖a * u + b * v‖ ^ 2 ≤ (‖a‖ * ‖u‖ + ‖b‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])) 2
  have hmul : A * B * (‖a‖ * ‖u‖ + ‖b‖ * ‖v‖) ^ 2 ≤
      A * B * ((‖a‖ ^ 2 / A + ‖b‖ ^ 2 / B) * (A * ‖u‖ ^ 2 + B * ‖v‖ ^ 2)) := by
    have hid : A * B * ((‖a‖ ^ 2 / A + ‖b‖ ^ 2 / B) * (A * ‖u‖ ^ 2 + B * ‖v‖ ^ 2)) -
        A * B * (‖a‖ * ‖u‖ + ‖b‖ * ‖v‖) ^ 2 = (B * ‖a‖ * ‖v‖ - A * ‖b‖ * ‖u‖) ^ 2 := by
      field_simp [hA.ne', hB.ne']; ring
    nlinarith [sq_nonneg (B * ‖a‖ * ‖v‖ - A * ‖b‖ * ‖u‖)]
  exact hsq.trans (le_of_mul_le_mul_left hmul (mul_pos hA hB))

private lemma psiTheta_le_mul_of_le {d : ℕ} [NeZero d] {θ μ : ℝ}
    (hθ : 0 < θ) (hθμ : θ ≤ μ) (ξ : EuclideanSpace ℝ (Fin d)) :
    psiTheta d θ ξ ≤ psiTheta d μ ξ * (d : ℝ) ^ (2 * (1 / θ - 1 / μ)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hμ : 0 < μ := hθ.trans_le hθμ
  rcases eq_or_lt_of_le hθμ with rfl | hlt
  · simp
  · have hpq : Real.HolderConjugate (μ / θ) (1 / (1 - θ / μ)) := by
      rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hθ).mpr hlt, ?_⟩
      field_simp [hθ.ne', hμ.ne', (sub_ne_zero.mpr (ne_of_lt ((div_lt_one hμ).mpr hlt)))]; ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun j : Fin d ↦ |ξ j| ^ θ) (g := fun _ : Fin d ↦ (1 : ℝ)) hpq
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ) (fun _ _ ↦ zero_le_one)
    simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, one_div_div, div_one] at hholder
    have hpow_j : ∀ j : Fin d, (|ξ j| ^ θ) ^ (μ / θ) = |ξ j| ^ μ := fun j ↦ by
      rw [← Real.rpow_mul (abs_nonneg (ξ j)), mul_div_cancel₀ _ hθ.ne']
    simp_rw [hpow_j] at hholder
    have hsum_nonneg : 0 ≤ ∑ j : Fin d, |ξ j| ^ θ :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ
    have hμ_nonneg : 0 ≤ ∑ j : Fin d, |ξ j| ^ μ :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) μ
    rw [psiTheta_eq]
    refine (Real.rpow_le_rpow hsum_nonneg hholder (div_nonneg zero_le_two hθ.le)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hμ_nonneg _) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hμ_nonneg, ← Real.rpow_mul hd.le,
      show θ / μ * (2 / θ) = 2 / μ by field_simp [hθ.ne', hμ.ne'],
      show (1 - θ / μ) * (2 / θ) = 2 * (1 / θ - 1 / μ) by field_simp [hθ.ne', hμ.ne']]; rfl

private lemma psiTheta_rpow_le_weighted {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (psiTheta d θ ξ) ^ η ≤
      (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ +
        lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hν : 0 < ν := hη.trans hην
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hq : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hpi (sq_pos_of_pos hδ)
  have hpsi : (psiTheta d θ ξ) ^ η ≤
      (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * (psiTheta d μ ξ) ^ η := by
    refine (Real.rpow_le_rpow (psiTheta_nonneg d θ ξ)
      (psiTheta_le_mul_of_le hθ hθμ ξ) hη.le).trans_eq ?_
    rw [Real.mul_rpow (psiTheta_nonneg d μ ξ) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hd.le, mul_comm]; congr 2; ring
  set w₁ : ℝ := 1 - η / ν
  set w₂ : ℝ := η / ν
  have hw : w₁ + w₂ = 1 := sub_add_cancel 1 (η / ν)
  set v₁ : ℝ := (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν)
  set v₂ : ℝ := (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) *
    ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν - 1) * (psiTheta d μ ξ) ^ ν
  have hv₁ : 0 ≤ v₁ := mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _)
  have hv₂ : 0 ≤ v₂ := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _))
    (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr ((div_le_one hν).mpr hην.le)) (div_nonneg hη.le hν.le) hv₁ hv₂ hw
  have hgeom : v₁ ^ w₁ * v₂ ^ w₂ =
      (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * (psiTheta d μ ξ) ^ η := by
    dsimp only [v₁, v₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _))
        (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν),
      Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hd.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul hd.le,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul (psiTheta_nonneg d μ ξ)]
    have h1 : (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ) * w₁) *
        (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ) * w₂) = (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) := by
      rw [← Real.rpow_add hd, ← mul_add, hw, mul_one]
    have h2 : ((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν * w₁) *
        ((2 * Real.pi) ^ d / δ ^ 2) ^ ((η / ν - 1) * w₂) = 1 := by
      rw [← Real.rpow_add hq, show η / ν * w₁ + (η / ν - 1) * w₂ = 0 by simp only [w₁, w₂]; ring,
        Real.rpow_zero]
    have h3 : ν * w₂ = η := by simp only [w₂]; exact mul_div_cancel₀ η hν.ne'
    calc
      _ = ((d : ℝ) ^ (2 * η * (1 / θ - 1 / μ) * w₁) *
            (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ) * w₂)) *
          (((2 * Real.pi) ^ d / δ ^ 2) ^ (η / ν * w₁) *
            ((2 * Real.pi) ^ d / δ ^ 2) ^ ((η / ν - 1) * w₂)) *
          (psiTheta d μ ξ) ^ (ν * w₂) := by ring
      _ = (d : ℝ) ^ (2 * η * (1 / θ - 1 / μ)) * (psiTheta d μ ξ) ^ η := by
            rw [h1, h2, mul_one, h3]
  have harith : w₁ * v₁ + w₂ * v₂ =
      (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ +
        lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν := by
    rw [lambda1GenLaplace, lambda2GenLaplace]; dsimp only [w₁, w₂, v₁, v₂]; field_simp [hpi.ne']
  exact hpsi.trans (hgeom.symm.trans_le (hamgm.trans_eq harith))

private lemma hasFourierRepLp_smul {d : ℕ} {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx) (c : ℂ) : HasFourierRepLp 2 (c • x) (c • fx) := by
  change nonUnitaryFourierTD d (c • x) = Lp.toTemperedDistribution (c • fx)
  rw [map_smul, hfx]; ext ψ
  rw [smul_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c fx] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma ae_smul_mul {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℂ}
    {g fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ᵐ ξ, g ξ = w ξ * fx ξ) (c : ℂ) : ∀ᵐ ξ, (c • g) ξ = w ξ * (c • fx) ξ := by
  filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul c fx, h] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring

private lemma admissiblePoint_smul {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ 2 x) (c : ℂ) :
    AdmissiblePoint φ ψ 2 (c • x) := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  exact ⟨c • fx, c • φfx, c • ψfx, hasFourierRepLp_smul hfx c, ae_smul_mul hφ c, ae_smul_mul hψ c⟩

private lemma opD_smul {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ 2 x) (c : ℂ) :
    opD φ ψ 2 (c • x) = c • opD φ ψ 2 x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opD_eq_of_hasFourierRepLp (hasFourierRepLp_smul hfx c) (ae_smul_mul hφ c) (ae_smul_mul hψ c),
    opD_eq_of_hasFourierRepLp hfx hφ hψ, map_smul]

private lemma opLambda_smul {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ 2 x) (c : ℂ) :
    opLambda φ ψ 2 (c • x) = c • opLambda φ ψ 2 x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opLambda_eq_of_hasFourierRepLp (hasFourierRepLp_smul hfx c) (ae_smul_mul hφ c)
    (ae_smul_mul hψ c), opLambda_eq_of_hasFourierRepLp hfx hφ hψ, map_smul]

end Helpers

/-! ### Theorem 2: Optimal Recovery and Sharp Carlson/Kolmogorov Inequality in $L^2(\mathbb{R}^d)$
-/

section Theorem2

/-- Any multiplier satisfying `IsOptimalGenLaplaceMultiplier` produces an $L^2(\mathbb{R}^d)$
product $a \cdot \psi_\theta^{\eta/2} \cdot y$ for every $y \in L^2(\mathbb{R}^d)$. -/
theorem memLp_mul_genLaplaceSymbol_of_isOptimal {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hδ : 0 < δ)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsOptimalGenLaplaceMultiplier d θ η μ ν δ a)
    (y : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun ξ ↦ a ξ * genLaplaceSymbol d θ η ξ * y ξ) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hA : 0 < (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ :=
    mul_pos (pow_pos Real.two_pi_pos d) (lambda1GenLaplace_pos hη hην hδ)
  have hC : 0 < lambda2GenLaplace d θ η μ ν δ := lambda2GenLaplace_pos hη hην hδ
  have hbound : ∀ ξ, ‖a ξ * genLaplaceSymbol d θ η ξ‖ ≤
      Real.sqrt ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) := by
    intro ξ
    have hopt := ha.2 ξ
    have hterm1 : 0 ≤ ‖1 - a ξ‖ ^ 2 /
        (lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν))
    have hpsi : 0 ≤ (psiTheta d θ ξ) ^ η := Real.rpow_nonneg (psiTheta_nonneg d θ ξ) η
    have hle1 : (psiTheta d θ ξ) ^ η *
        (‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ)) ≤ 1 := by nlinarith
    have hsq : ‖a ξ * genLaplaceSymbol d θ η ξ‖ ^ 2 ≤
        (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ := by
      rw [norm_mul, mul_pow, norm_genLaplaceSymbol_sq]
      exact (div_le_one hA).mp (by
        have hr : ‖a ξ‖ ^ 2 * (psiTheta d θ ξ) ^ η /
            ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) =
            (psiTheta d θ ξ) ^ η *
              (‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ)) := by ring
        linarith)
    exact Real.le_sqrt_of_sq_le hsq
  exact (memLp_top_of_bound ((ha.1.mul (measurable_genLaplaceSymbol d θ η)).aestronglyMeasurable)
    _ (Filter.Eventually.of_forall hbound)).mul (Lp.memLp y)

private lemma methodError_freqMultiplierRecoveryL2_le {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hδ : 0 < δ)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsOptimalGenLaplaceMultiplier d θ η μ ν δ a) :
    methodError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ
      (freqMultiplierRecoveryL2 d (genLaplaceSymbol d θ η) a) ≤
      ENNReal.ofReal (optimalErrorGenLaplaceL2 d θ η μ ν δ) := by
  set φ := genLaplaceSymbol d μ ν
  set ψ := genLaplaceSymbol d θ η
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hA : 0 < (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ :=
    mul_pos hpi (lambda1GenLaplace_pos hη hην hδ)
  have hC : 0 < lambda2GenLaplace d θ η μ ν δ := lambda2GenLaplace_pos hη hην hδ
  refine methodError_le fun x hx fx hfx y hy ↦ ?_
  obtain ⟨fx₀, φfx, ψfx, hfx₀, hφ, hψ⟩ := hx.1
  have hfx_eq : fx₀ = fx := hfx₀.unique hfx; subst fx₀
  have hmem := memLp_mul_genLaplaceSymbol_of_isOptimal hη hην hδ ha y
  set mfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hmem.toLp _
  rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ,
    freqMultiplierRecoveryL2_eq_of_memLp hmem, edist_dist, dist_eq_norm, ← map_sub]
  have hnorm_sq : ‖nonUnitaryFourierInvL2 d (ψfx - mfx)‖ ^ 2 ≤
      (optimalErrorGenLaplaceL2 d θ η μ ν δ) ^ 2 := by
    rw [norm_nonUnitaryFourierInvL2_sq, norm_sq_Lp_two_eq_integral]
    have hae : ∀ᵐ ξ, ‖(ψfx - mfx) ξ‖ ^ 2 ≤
        lambda2GenLaplace d θ η μ ν δ * ‖φfx ξ‖ ^ 2 +
          (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ * ‖(fx - y) ξ‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub ψfx mfx, hψ, hmem.coeFn_toLp, hφ, Lp.coeFn_sub fx y] with
        ξ hsub hψξ hmξ hφξ hfyξ
      rw [hsub, Pi.sub_apply, hψξ, hmξ,
        show ψ ξ * fx ξ - a ξ * ψ ξ * y ξ =
          ψ ξ * ((1 - a ξ) * fx ξ + a ξ * (fx ξ - y ξ)) by ring,
        norm_mul, mul_pow, norm_genLaplaceSymbol_sq, hφξ, norm_mul, mul_pow,
        norm_genLaplaceSymbol_sq, hfyξ, Pi.sub_apply]
      rcases eq_or_lt_of_le (psiTheta_nonneg d μ ξ) with hμ0 | hμpos
      · have hξ0 : ξ = 0 := by
          ext j; by_contra hj
          have hsum_pos : 0 < ∑ i : Fin d, |ξ i| ^ μ :=
            Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (ξ i)) μ)
              ⟨j, Finset.mem_univ j, Real.rpow_pos_of_pos (abs_pos.mpr hj) μ⟩
          have hpos : 0 < psiTheta d μ ξ := by
            rw [psiTheta_eq]; exact Real.rpow_pos_of_pos hsum_pos (2 / μ)
          linarith
        have h0 : psiTheta d θ 0 = 0 := by
          rw [psiTheta_eq]
          simp [Real.zero_rpow hθ.ne', Real.zero_rpow (div_ne_zero two_ne_zero hθ.ne')]
        rw [hξ0, h0, Real.zero_rpow hη.ne', zero_mul]
        exact add_nonneg
          (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg (psiTheta_nonneg d μ 0) ν) (sq_nonneg _)))
          (mul_nonneg hA.le (sq_nonneg _))
      · have hCξ : 0 < lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν :=
          mul_pos hC (Real.rpow_pos_of_pos hμpos ν)
        have hcs := norm_add_mul_sq_le (a := 1 - a ξ) (b := a ξ)
          (u := fx ξ) (v := fx ξ - y ξ) hCξ hA
        have hnonneg : 0 ≤ (lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) * ‖fx ξ‖ ^ 2 +
            ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) * ‖fx ξ - y ξ‖ ^ 2 := by positivity
        calc
          (psiTheta d θ ξ) ^ η * ‖(1 - a ξ) * fx ξ + a ξ * (fx ξ - y ξ)‖ ^ 2
              ≤ ((psiTheta d θ ξ) ^ η *
                  (‖1 - a ξ‖ ^ 2 / (lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) +
                    ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ))) *
                ((lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) * ‖fx ξ‖ ^ 2 +
                  ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) * ‖fx ξ - y ξ‖ ^ 2) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs
                  (Real.rpow_nonneg (psiTheta_nonneg d θ ξ) η)
          _ ≤ 1 * ((lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν) * ‖fx ξ‖ ^ 2 +
                  ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ) * ‖fx ξ - y ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (ha.2 ξ) hnonneg
          _ = lambda2GenLaplace d θ η μ ν δ * ((psiTheta d μ ξ) ^ ν * ‖fx ξ‖ ^ 2) +
                (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ * ‖fx ξ - y ξ‖ ^ 2 := by ring
    have hint_φ := (integrable_norm_sq_of_memLp (Lp.memLp φfx)).const_mul
      (lambda2GenLaplace d θ η μ ν δ)
    have hint_z := (integrable_norm_sq_of_memLp (Lp.memLp (fx - y))).const_mul
      ((2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ)
    have hint_le := integral_mono_ae (integrable_norm_sq_of_memLp (Lp.memLp (ψfx - mfx)))
      (hint_φ.add hint_z) hae
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_add hint_φ hint_z, integral_const_mul, integral_const_mul,
      ← norm_sq_Lp_two_eq_integral φfx, ← norm_sq_Lp_two_eq_integral (fx - y)] at hint_le
    have hD_sq : ((2 * Real.pi) ^ d)⁻¹ * ‖φfx‖ ^ 2 ≤ 1 := by
      rw [← norm_opD_sq_eq hfx hφ hψ]; exact pow_le_one₀ (norm_nonneg _) hx.2
    calc
      ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, ‖(ψfx - mfx) ξ‖ ^ 2 ∂volume
          ≤ ((2 * Real.pi) ^ d)⁻¹ *
              (lambda2GenLaplace d θ η μ ν δ * ‖φfx‖ ^ 2 +
                (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ * ‖fx - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi.le)
      _ = lambda2GenLaplace d θ η μ ν δ * (((2 * Real.pi) ^ d)⁻¹ * ‖φfx‖ ^ 2) +
            lambda1GenLaplace d θ η μ ν δ * ‖fx - y‖ ^ 2 := by field_simp [hpi.ne']
      _ ≤ lambda2GenLaplace d θ η μ ν δ * 1 + lambda1GenLaplace d θ η μ ν δ * δ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hD_sq hC.le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
                (lambda1GenLaplace_pos hη hην hδ).le)
      _ = (optimalErrorGenLaplaceL2 d θ η μ ν δ) ^ 2 := by
            rw [mul_one, lambda_comb_eq_optimalError_sq hδ]
  have hsq := Real.sqrt_le_sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (optimalErrorGenLaplaceL2_pos hδ).le] at hsq
  exact ENNReal.ofReal_le_ofReal hsq

/-- Nonemptiness of the optimal multiplier family: `canonicalGenLaplaceMultiplier` satisfies
`IsOptimalGenLaplaceMultiplier`. -/
theorem isOptimalGenLaplaceMultiplier_canonical {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ) :
    IsOptimalGenLaplaceMultiplier d θ η μ ν δ
      (canonicalGenLaplaceMultiplier d θ η μ ν δ) := by
  have hA : 0 < (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ :=
    mul_pos (pow_pos Real.two_pi_pos d) (lambda1GenLaplace_pos hη hην hδ)
  have hC : 0 < lambda2GenLaplace d θ η μ ν δ := lambda2GenLaplace_pos hη hην hδ
  refine ⟨?_, ?_⟩
  · unfold canonicalGenLaplaceMultiplier
    exact Complex.measurable_ofReal.comp (measurable_const.div
      (measurable_const.add (measurable_const.mul ((measurable_psiTheta d μ).pow_const _))))
  · intro ξ
    set A : ℝ := (2 * Real.pi) ^ d * lambda1GenLaplace d θ η μ ν δ
    set B : ℝ := lambda2GenLaplace d θ η μ ν δ * (psiTheta d μ ξ) ^ ν
    have hB : 0 ≤ B := mul_nonneg hC.le (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν)
    have hAB : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
    have ha : canonicalGenLaplaceMultiplier d θ η μ ν δ ξ = ((A / (A + B) : ℝ) : ℂ) := rfl
    have h1a : 1 - canonicalGenLaplaceMultiplier d θ η μ ν δ ξ = ((B / (A + B) : ℝ) : ℂ) := by
      rw [ha, ← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; field_simp [hAB.ne']; ring
    have hna : ‖canonicalGenLaplaceMultiplier d θ η μ ν δ ξ‖ ^ 2 = (A / (A + B)) ^ 2 := by
      rw [ha, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hA.le hAB.le)]
    have hn1a : ‖1 - canonicalGenLaplaceMultiplier d θ η μ ν δ ξ‖ ^ 2 = (B / (A + B)) ^ 2 := by
      rw [h1a, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hB hAB.le)]
    have hsum : ‖1 - canonicalGenLaplaceMultiplier d θ η μ ν δ ξ‖ ^ 2 / B +
        ‖canonicalGenLaplaceMultiplier d θ η μ ν δ ξ‖ ^ 2 / A = (A + B)⁻¹ := by
      rw [hn1a, hna]
      rcases eq_or_lt_of_le hB with hB0 | hBpos
      · simp [← hB0, hA.ne']
      · field_simp [hA.ne', hBpos.ne', hAB.ne']; ring
    rw [hsum]
    exact (mul_inv_le_iff₀ hAB).mpr (by
      simpa only [one_mul, A, B] using psiTheta_rpow_le_weighted hη hην hθ hθμ hδ ξ)

private lemma memLp_genLaplace_of_ball_bound {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg_mem : MemLp g 2 volume) (hfg : (fx : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g)
    (hg_off : ∀ ξ, ξ ∉ B → g ξ = 0) {θ η M : ℝ}
    (hbound : ∀ ξ ∈ B, ‖genLaplaceSymbol d θ η ξ‖ ≤ M) :
    MemLp (fun ξ ↦ genLaplaceSymbol d θ η ξ * fx ξ) 2 volume := by
  refine MemLp.of_le_mul (c := M) hg_mem
    ((measurable_genLaplaceSymbol d θ η).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable fx)) ?_
  filter_upwards [hfg] with ξ hξ
  rw [hξ, norm_mul]
  by_cases hmem : ξ ∈ B
  · exact mul_le_mul_of_nonneg_right (hbound ξ hmem) (norm_nonneg _)
  · simp [hg_off ξ hmem]

private lemma integral_indicator_ball_sq_eq {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume.real B) (K δ : ℝ) :
    ∫ ξ, B.indicator (fun _ ↦ K * (δ / Real.sqrt (volume.real B)) ^ 2) ξ ∂volume = K * δ ^ 2 := by
  rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, div_pow,
    Real.sq_sqrt hB_pos.le]
  field_simp [hB_pos.ne']

private lemma optimalError_le_sup_opLambda {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ) :
    ENNReal.ofReal (optimalErrorGenLaplaceL2 d θ η μ ν δ) ≤
      ⨆ (x ∈ recoveryClass (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2)
        (fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (_ : HasFourierRepLp 2 x fx) (_ : ‖fx‖ ≤ δ),
        ENNReal.ofReal
          ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hν : 0 < ν := hη.trans hην
  have hμ : 0 < μ := hθ.trans_le hθμ
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hq : 0 < (2 * Real.pi) ^ d / δ ^ 2 := div_pos hpi (sq_pos_of_pos hδ)
  set R₀ : ℝ := (d : ℝ) ^ (-(1 / μ)) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν))
  have hR₀ : 0 < R₀ := mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hq _)
  set ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hball_lb : ∀ ε ∈ Set.Ioo (0 : ℝ) (R₀ / 2),
      ENNReal.ofReal
        (δ / (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η) ≤
        ⨆ (x ∈ recoveryClass (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2)
          (fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (_ : HasFourierRepLp 2 x fx) (_ : ‖fx‖ ≤ δ),
          ENNReal.ofReal
            ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ := by
    intro ε ⟨hε0, hεR⟩
    set ξhat : EuclideanSpace ℝ (Fin d) := (R₀ - ε) • ones
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ξhat ε
    have hB_meas : MeasurableSet B := measurableSet_ball
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume ξhat hε0
    have hB_lt : volume B < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall ξhat ε).measure_lt_top
    have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
    set c : ℂ := ((δ / Real.sqrt (volume.real B) : ℝ) : ℂ)
    set g : EuclideanSpace ℝ (Fin d) → ℂ := B.indicator (fun _ ↦ c)
    have hg_mem : MemLp g 2 volume :=
      memLp_indicator_const 2 hB_meas.nullMeasurableSet c (Or.inr hB_lt.ne)
    set fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_mem.toLp g
    set x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := mkOfFourierRep fx
    have hnorm_c : ‖c‖ ^ 2 = (δ / Real.sqrt (volume.real B)) ^ 2 := by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _))]
    have hfx_norm : ‖fx‖ ≤ δ := by
      have hfx_sq : ‖fx‖ ^ 2 = δ ^ 2 := by
        rw [norm_sq_Lp_two_eq_integral]
        have hint : ∫ ξ, ‖fx ξ‖ ^ 2 ∂volume =
            ∫ ξ, B.indicator (fun _ ↦ (1 : ℝ) * (δ / Real.sqrt (volume.real B)) ^ 2) ξ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
          rw [hξ]; by_cases hξB : ξ ∈ B <;> simp [g, hξB, hnorm_c]
        rw [hint, integral_indicator_ball_sq_eq hB_meas hB_real_pos 1 δ, one_mul]
      have hsq := Real.sqrt_le_sqrt hfx_sq.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hδ.le] at hsq
    have hcoord : ∀ ξ ∈ B, ∀ j : Fin d, R₀ - 2 * ε < ξ j ∧ ξ j < R₀ := by
      intro ξ hξ j
      have habs : |ξ j - ξhat j| ≤ dist ξ ξhat := by
        simpa [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (ξ - ξhat) j
      have hlt : |ξ j - (R₀ - ε)| < ε := by
        have hhat : ξhat j = R₀ - ε := by simp [ξhat, ones, PiLp.smul_apply]
        rw [← hhat]; exact habs.trans_lt (Metric.mem_ball.mp hξ)
      rw [abs_lt] at hlt; constructor <;> linarith
    have hsum_ub : ∀ (p : ℝ), 0 < p → ∀ ξ ∈ B, ∑ j : Fin d, |ξ j| ^ p ≤ (d : ℝ) * R₀ ^ p := by
      intro p hp ξ hξ
      have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ by
        obtain ⟨hl, hu⟩ := hcoord ξ hξ j
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨by linarith, hu.le⟩) hp.le
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
    have hψμ_ub : ∀ ξ ∈ B, (psiTheta d μ ξ) ^ ν ≤ (2 * Real.pi) ^ d / δ ^ 2 := by
      intro ξ hξ
      have hsum : ∑ j : Fin d, |ξ j| ^ μ ≤ ((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) := by
        refine (hsum_ub μ hμ ξ hξ).trans_eq ?_
        dsimp only [R₀]
        rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _),
          ← Real.rpow_mul hd.le, ← Real.rpow_mul hq.le,
          show -(1 / μ) * μ = -1 by field_simp [hμ.ne'], Real.rpow_neg_one, ← mul_assoc,
          mul_inv_cancel₀ hd.ne', one_mul, show 1 / (2 * ν) * μ = μ / (2 * ν) by ring]
      rw [psiTheta_eq, ← Real.rpow_mul
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) μ)]
      refine (Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) μ)
        hsum (mul_nonneg (div_nonneg zero_le_two hμ.le) hν.le)).trans_eq ?_
      rw [← Real.rpow_mul hq.le,
        show μ / (2 * ν) * (2 / μ * ν) = 1 by field_simp [hμ.ne', hν.ne'], Real.rpow_one]
    have hψθ_lb : ∀ ξ ∈ B, (d : ℝ) ^ (2 * η / θ) * (R₀ - 2 * ε) ^ (2 * η) ≤
        (psiTheta d θ ξ) ^ η := by
      intro ξ hξ
      have hRε : 0 < R₀ - 2 * ε := by linarith
      have hsum : (d : ℝ) * (R₀ - 2 * ε) ^ θ ≤ ∑ j : Fin d, |ξ j| ^ θ := by
        have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
          Real.rpow_le_rpow hRε.le (le_abs.mpr (Or.inl (hcoord ξ hξ j).1.le)) hθ.le
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
      rw [psiTheta_eq, ← Real.rpow_mul
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ)]
      refine Eq.trans_le ?_ (Real.rpow_le_rpow
        (mul_nonneg hd.le (Real.rpow_nonneg hRε.le θ)) hsum
        (mul_nonneg (div_nonneg zero_le_two hθ.le) hη.le))
      rw [Real.mul_rpow hd.le (Real.rpow_nonneg hRε.le θ), ← Real.rpow_mul hRε.le]
      congr 1 <;> [congr 1; congr 1] <;> field_simp [hθ.ne']
    have hφ_mem : MemLp (fun ξ ↦ genLaplaceSymbol d μ ν ξ * fx ξ) 2 volume := by
      refine memLp_genLaplace_of_ball_bound (B := B)
        (M := ((2 * Real.pi) ^ d / δ ^ 2) ^ ((1 : ℝ) / 2))
        hg_mem hg_mem.coeFn_toLp (fun ξ h ↦ by simp [g, h]) fun ξ hmemB ↦ ?_
      rw [norm_genLaplaceSymbol,
        show (psiTheta d μ ξ) ^ (ν / 2) = ((psiTheta d μ ξ) ^ ν) ^ ((1 : ℝ) / 2) by
          rw [← Real.rpow_mul (psiTheta_nonneg d μ ξ)]; congr 1; ring]
      exact Real.rpow_le_rpow
        (Real.rpow_nonneg (psiTheta_nonneg d μ ξ) ν) (hψμ_ub ξ hmemB) (by norm_num)
    have hψ_mem : MemLp (fun ξ ↦ genLaplaceSymbol d θ η ξ * fx ξ) 2 volume := by
      refine memLp_genLaplace_of_ball_bound (B := B)
        (M := (d : ℝ) ^ (η / θ) * R₀ ^ η)
        hg_mem hg_mem.coeFn_toLp (fun ξ h ↦ by simp [g, h]) fun ξ hmemB ↦ ?_
      rw [norm_genLaplaceSymbol, psiTheta_eq, ← Real.rpow_mul
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ)]
      refine (Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ)
        (hsum_ub θ hθ ξ hmemB)
        (mul_nonneg (div_nonneg zero_le_two hθ.le) (div_nonneg hη.le zero_le_two))).trans_eq ?_
      rw [Real.mul_rpow hd.le (Real.rpow_nonneg hR₀.le θ), ← Real.rpow_mul hR₀.le,
        show 2 / θ * (η / 2) = η / θ by ring, mul_div_cancel₀ η hθ.ne']
    have hadm : AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x :=
      admissiblePoint_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp
    have hint_ind : ∀ K : ℝ, Integrable
        (B.indicator (fun _ ↦ K * (δ / Real.sqrt (volume.real B)) ^ 2)) volume := fun K ↦
      memLp_one_iff_integrable.mp
        (memLp_indicator_const 1 hB_meas.nullMeasurableSet _ (Or.inr hB_lt.ne))
    have hD_norm : ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤ 1 := by
      have hD_sq : ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ 2 ≤ 1 := by
        rw [opD_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp,
          norm_nonUnitaryFourierInvL2_sq, norm_sq_Lp_two_eq_integral]
        have hint_le : ∫ ξ, ‖(hφ_mem.toLp _) ξ‖ ^ 2 ∂volume ≤
            ∫ ξ, B.indicator (fun _ ↦ ((2 * Real.pi) ^ d / δ ^ 2) *
              (δ / Real.sqrt (volume.real B)) ^ 2) ξ ∂volume := by
          refine integral_mono_ae (integrable_norm_sq_of_memLp (Lp.memLp _)) (hint_ind _) ?_
          filter_upwards [hφ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with ξ h1 h2
          rw [h1, h2]; by_cases hmemB : ξ ∈ B
          · simp only [g, hmemB, Set.indicator_of_mem, norm_mul, mul_pow,
              norm_genLaplaceSymbol_sq, hnorm_c]
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_right (hψμ_ub ξ hmemB) (sq_nonneg _)
          · simp [g, hmemB]
        rw [integral_indicator_ball_sq_eq hB_meas hB_real_pos _ δ] at hint_le
        refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi.le)).trans_eq ?_
        field_simp [hpi.ne', hδ.ne']
      have hsq := Real.sqrt_le_sqrt hD_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq
    have hΛ_lb : δ / (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η ≤
        ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ := by
      have hΛ_sq : (δ / (2 * Real.pi) ^ ((d : ℝ) / 2) *
          (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η) ^ 2 ≤
          ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ 2 := by
        rw [opLambda_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp,
          norm_nonUnitaryFourierInvL2_sq, norm_sq_Lp_two_eq_integral]
        have hint_ge : ∫ ξ, B.indicator (fun _ ↦
            ((d : ℝ) ^ (2 * η / θ) * (R₀ - 2 * ε) ^ (2 * η)) *
              (δ / Real.sqrt (volume.real B)) ^ 2) ξ ∂volume ≤
            ∫ ξ, ‖(hψ_mem.toLp _) ξ‖ ^ 2 ∂volume := by
          refine integral_mono_ae (hint_ind _) (integrable_norm_sq_of_memLp (Lp.memLp _)) ?_
          filter_upwards [hψ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with ξ h1 h2
          rw [h1, h2]; by_cases hmemB : ξ ∈ B
          · simp only [g, hmemB, Set.indicator_of_mem, norm_mul, mul_pow,
              norm_genLaplaceSymbol_sq, hnorm_c]
            exact mul_le_mul_of_nonneg_right (hψθ_lb ξ hmemB) (sq_nonneg _)
          · simp [g, hmemB]
        rw [integral_indicator_ball_sq_eq hB_meas hB_real_pos _ δ] at hint_ge
        have hLHS_eq : (δ / (2 * Real.pi) ^ ((d : ℝ) / 2) *
            (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η) ^ 2 =
            ((2 * Real.pi) ^ d)⁻¹ *
              (((d : ℝ) ^ (2 * η / θ) * (R₀ - 2 * ε) ^ (2 * η)) * δ ^ 2) := by
          rw [mul_pow, mul_pow, div_pow, rpow_sq_real Real.two_pi_pos.le,
            mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast,
            rpow_sq_real hd.le, rpow_sq_real (by linarith : 0 ≤ R₀ - 2 * ε)]
          field_simp [hpi.ne']
        rw [hLHS_eq]; exact mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hpi.le)
      have hsq := Real.sqrt_le_sqrt hΛ_sq
      have hnonneg_lb : 0 ≤ δ / (2 * Real.pi) ^ ((d : ℝ) / 2) *
          (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η :=
        mul_nonneg (mul_nonneg (div_nonneg hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _))
          (Real.rpow_nonneg hd.le _)) (Real.rpow_nonneg (by linarith) η)
      rwa [Real.sqrt_sq hnonneg_lb, Real.sqrt_sq (norm_nonneg _)] at hsq
    exact (ENNReal.ofReal_le_ofReal hΛ_lb).trans (le_iSup₂_of_le x ⟨hadm, hD_norm⟩
      (le_iSup₂_of_le fx (hasFourierRepLp_mkOfFourierRep fx) (le_iSup_of_le hfx_norm le_rfl)))
  have hlim_val : δ / (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (η / θ) * (R₀ - 2 * 0) ^ η =
      optimalErrorGenLaplaceL2 d θ η μ ν δ := by
    rw [mul_zero, sub_zero]; dsimp only [R₀]
    rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hd.le, ← Real.rpow_mul hq.le, optimalErrorGenLaplaceL2]
    have hq_eq : ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν) * η) =
        (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (-(η / ν)) := by
      have hsq_base : (2 * Real.pi) ^ d / δ ^ 2 =
          ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (-2 : ℝ)) := by
        rw [Real.rpow_neg (div_nonneg hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _)),
          Real.rpow_two, div_pow, rpow_sq_real Real.two_pi_pos.le,
          mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, inv_div]
      rw [hsq_base, ← Real.rpow_mul (div_nonneg hδ.le (Real.rpow_nonneg Real.two_pi_pos.le _))]
      congr 1; field_simp [hν.ne']
    have hd_exp : (d : ℝ) ^ (η / θ) * (d : ℝ) ^ (-(1 / μ) * η) =
        (d : ℝ) ^ (η * (1 / θ - 1 / μ)) := by rw [← Real.rpow_add hd]; congr 1; ring
    have hδ_exp : (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
        (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (-(η / ν)) =
        (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - η / ν) := by
      nth_rw 1 [← Real.rpow_one (δ / (2 * Real.pi) ^ ((d : ℝ) / 2))]
      rw [← Real.rpow_add (div_pos hδ (Real.rpow_pos_of_pos Real.two_pi_pos _))]; congr 1
    rw [hq_eq]
    calc
      δ / (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (η / θ) *
          ((d : ℝ) ^ (-(1 / μ) * η) * (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (-(η / ν)))
          = ((d : ℝ) ^ (η / θ) * (d : ℝ) ^ (-(1 / μ) * η)) *
              ((δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
                (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (-(η / ν))) := by ring
      _ = (d : ℝ) ^ (η * (1 / θ - 1 / μ)) *
            (δ / (2 * Real.pi) ^ ((d : ℝ) / 2)) ^ (1 - η / ν) := by rw [hd_exp, hδ_exp]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ ENNReal.ofReal
        (δ / (2 * Real.pi) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (η / θ) * (R₀ - 2 * ε) ^ η)) 0 := by
    refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.mul continuousAt_const ?_)
    exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (by dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith)))
  have hne : Filter.NeBot (𝓝[Set.Ioo (0 : ℝ) (R₀ / 2)] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by linarith : (0 : ℝ) ≠ R₀ / 2)]
      exact Set.left_mem_Icc.mpr (by linarith))
  have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) (R₀ / 2)))
  rw [hlim_val] at htend
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hball_lb)

/-- Exact optimal recovery error (`\eqref{E}`) in $L^2(\mathbb{R}^d)$ for generalized Laplace
operators $\Lambda_\theta^{\eta/2}$ from $\Lambda_\mu^{\nu/2}$. -/
theorem optimalRecoveryError_genLaplace_L2 {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ =
      ENNReal.ofReal (optimalErrorGenLaplaceL2 d θ η μ ν δ) := by
  refine le_antisymm ?_ ((optimalError_le_sup_opLambda hη hην hθ hθμ hδ).trans
    (iSup₂_le fun _ hx ↦ iSup₂_le fun _ hfx ↦ iSup_le fun hfx_norm ↦
      norm_opLambda_le_optimalRecoveryError hx hfx hfx_norm))
  have ha := isOptimalGenLaplaceMultiplier_canonical (d := d) hη hην hθ hθμ hδ
  exact (iInf_le _ (freqMultiplierRecoveryL2 d (genLaplaceSymbol d θ η)
    (canonicalGenLaplaceMultiplier d θ η μ ν δ))).trans
    (methodError_freqMultiplierRecoveryL2_le hη hην hθ hδ ha)

/-- Optimality (`\eqref{mma}`, `\eqref{aa}`) of every frequency-multiplier recovery method
satisfying `IsOptimalGenLaplaceMultiplier`. -/
theorem methodError_freqMultiplierRecoveryL2_eq {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsOptimalGenLaplaceMultiplier d θ η μ ν δ a) :
    methodError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ
      (freqMultiplierRecoveryL2 d (genLaplaceSymbol d θ η) a) =
      optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ := by
  refine le_antisymm ?_ (iInf_le _ _)
  rw [optimalRecoveryError_genLaplace_L2 hη hην hθ hθμ hδ]
  exact methodError_freqMultiplierRecoveryL2_le hη hην hθ hδ ha

/-- Sharp Carlson/Kolmogorov-type inequality (`\eqref{Sl2}`) for generalized Laplace operators in
$L^2(\mathbb{R}^d)$. -/
theorem norm_opLambda_genLaplace_le {d : ℕ} [NeZero d] {θ η μ ν : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ)
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x)
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx) :
    ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
      sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) *
        ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν) := by
  have hν : 0 < ν := hη.trans hην
  by_cases hfx0 : ‖fx‖ = 0
  · obtain ⟨fx₀, φfx, ψfx, hfx₀, hφ, hψ⟩ := hx
    have hfx_eq : fx₀ = fx := hfx₀.unique hfx; subst fx₀
    have hψ_zero : ψfx = 0 := by
      apply Lp.ext
      filter_upwards [hψ, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with
        ξ h1 h2
      rw [h1, norm_eq_zero.mp hfx0, h2]; simp
    have hne1 : 1 - η / ν ≠ 0 := by
      intro h; linarith [(div_eq_one_iff_eq hν.ne').mp (sub_eq_zero.mp h).symm]
    rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ, hψ_zero, map_zero, norm_zero, hfx0,
      Real.zero_rpow hne1]; simp
  · have hfx_pos : 0 < ‖fx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
          sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) *
            (‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ + ε) ^ (η / ν) := by
      intro ε hε
      set A : ℝ := ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ + ε
      have hA : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      set c : ℂ := ((A⁻¹ : ℝ) : ℂ)
      have hD_t : ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 (c • x)‖ ≤ 1 := by
        rw [opD_smul hx c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
        exact (inv_mul_le_iff₀ hA).mpr (by dsimp only [A]; linarith)
      set δx : ℝ := ‖c • fx‖
      have hδx_eq : δx = A⁻¹ * ‖fx‖ := by
        dsimp only [δx, c]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
      have hδx : 0 < δx := by rw [hδx_eq]; exact mul_pos (inv_pos.mpr hA) hfx_pos
      have hle_opt := norm_opLambda_le_optimalRecoveryError
        (⟨admissiblePoint_smul hx c, hD_t⟩ : c • x ∈ recoveryClass _ _ 2)
        (hasFourierRepLp_smul hfx c) le_rfl
      rw [optimalRecoveryError_genLaplace_L2 hη hην hθ hθμ hδx,
        ENNReal.ofReal_le_ofReal_iff (optimalErrorGenLaplaceL2_pos hδx).le,
        opLambda_smul hx c, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hA.le), optimalError_eq_sharpConst_mul hδx,
        hδx_eq, Real.mul_rpow (inv_nonneg.mpr hA.le) (norm_nonneg _), Real.inv_rpow hA.le]
        at hle_opt
      have hmulA := mul_le_mul_of_nonneg_left hle_opt hA.le
      have hA_cancel : A * (A⁻¹ * ‖opLambda (genLaplaceSymbol d μ ν)
          (genLaplaceSymbol d θ η) 2 x‖) =
          ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
      have hA_pow : A * (sharpConstGenLaplaceL2 d θ η μ ν *
          ((A ^ (1 - η / ν))⁻¹ * ‖fx‖ ^ (1 - η / ν))) =
          sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) * A ^ (η / ν) := by
        have hsplit : A = A ^ (1 - η / ν) * A ^ (η / ν) := by
          rw [← Real.rpow_add hA, sub_add_cancel, Real.rpow_one]
        nth_rw 1 [hsplit]
        calc
          _ = (A ^ (1 - η / ν) * (A ^ (1 - η / ν))⁻¹) *
                (sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) * A ^ (η / ν)) := by ring
          _ = sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) * A ^ (η / ν) := by
                rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hA _).ne', one_mul]
      rwa [hA_cancel, hA_pow] at hmulA
    have hcont : ContinuousAt (fun ε : ℝ ↦
        sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) *
          (‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ + ε) ^ (η / ν)) 0 :=
      ContinuousAt.mul continuousAt_const
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr (div_pos hη hν).le))
    have hne : Filter.NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero] at htend
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε_bound)

/-- Sharpness of `sharpConstGenLaplaceL2` in `\eqref{Sl2}`. -/
theorem sharpConstGenLaplaceL2_optimal {d : ℕ} [NeZero d] {θ η μ ν : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ)
    {C : ℝ} (hC : C < sharpConstGenLaplaceL2 d θ η μ ν) :
    ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x →
        ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          HasFourierRepLp 2 x fx →
          ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
            C * ‖fx‖ ^ (1 - η / ν) *
              ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν)) := by
  intro hall
  have hν : 0 < ν := hη.trans hην
  set C' : ℝ := max C 0
  have hC' : C' < sharpConstGenLaplaceL2 d θ η μ ν := max_lt hC sharpConstGenLaplaceL2_pos
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hsup_le : (⨆ (x ∈ recoveryClass (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2)
      (fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (_ : HasFourierRepLp 2 x fx) (_ : ‖fx‖ ≤ 1),
      ENNReal.ofReal ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖) ≤
      ENNReal.ofReal C' := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun fx hfx ↦ iSup_le fun hfx1 ↦ ENNReal.ofReal_le_ofReal ?_
    calc
      ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖
          ≤ C * ‖fx‖ ^ (1 - η / ν) *
              ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν) :=
            hall x hx.1 fx hfx
      _ ≤ C' * ‖fx‖ ^ (1 - η / ν) *
            ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
              (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ C' * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (norm_nonneg _) hfx1 (sub_nonneg.mpr ((div_le_one hν).mpr hην.le)))
            hC'0) (Real.rpow_le_one (norm_nonneg _) hx.2 (div_nonneg hη.le hν.le))
            (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC'0 zero_le_one)
      _ = C' := by ring
  have hopt_le := (optimalError_le_sup_opLambda hη hην hθ hθμ zero_lt_one).trans hsup_le
  rw [ENNReal.ofReal_le_ofReal_iff hC'0, optimalError_eq_sharpConst_mul zero_lt_one,
    Real.one_rpow, mul_one] at hopt_le
  linarith

/-- **Theorem 2**: Optimal recovery in $L^2(\mathbb{R}^d)$ of the fractional
generalized Laplace operator $\Lambda_\theta^{\eta/2}$ from noisy Fourier observations of
$\Lambda_\mu^{\nu/2}$, characterization of optimal frequency-multiplier methods, nonemptiness of
the multiplier family, and the sharp Carlson/Kolmogorov-type inequality (`\eqref{Sl2}`). -/
theorem theorem_2_generalizedLaplace_L2 {d : ℕ} [NeZero d] {θ η μ ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ μ) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ =
      ENNReal.ofReal (optimalErrorGenLaplaceL2 d θ η μ ν δ) ∧
    (∀ a : EuclideanSpace ℝ (Fin d) → ℂ,
      IsOptimalGenLaplaceMultiplier d θ η μ ν δ a →
      methodError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ
        (freqMultiplierRecoveryL2 d (genLaplaceSymbol d θ η) a) =
        optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 δ) ∧
    IsOptimalGenLaplaceMultiplier d θ η μ ν δ
      (canonicalGenLaplaceMultiplier d θ η μ ν δ) ∧
    (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x →
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx →
        ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
          sharpConstGenLaplaceL2 d θ η μ ν * ‖fx‖ ^ (1 - η / ν) *
            ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν)) ∧
    (∀ C < sharpConstGenLaplaceL2 d θ η μ ν,
      ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x →
          ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp 2 x fx →
            ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
              C * ‖fx‖ ^ (1 - η / ν) *
                ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν))) :=
  ⟨optimalRecoveryError_genLaplace_L2 hη hην hθ hθμ hδ,
   fun _ ha ↦ methodError_freqMultiplierRecoveryL2_eq hη hην hθ hθμ hδ ha,
   isOptimalGenLaplaceMultiplier_canonical hη hην hθ hθμ hδ,
   fun _ hx _ hfx ↦ norm_opLambda_genLaplace_le hη hην hθ hθμ hx hfx,
   fun _ hC ↦ sharpConstGenLaplaceL2_optimal hη hην hθ hθμ hC⟩

end Theorem2

/-! ### Corollary 2: Even-Order Generalized Laplacians $\mu = 2\nu$ and Coordinate Derivatives -/

section Corollary2

/-- Norm-squared decomposition $\|\Lambda_{2\nu}^{\nu/2} x\|_{L^2}^2 =
\sum_{j=1}^d \|D^{\nu e_j} x\|_{L^2}^2$ for $\nu > 0$. -/
theorem norm_opD_genLaplace_two_mul_sq_eq_sum {d : ℕ} {θ η ν : ℝ} (hν : 0 < ν)
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x) :
    ‖opD (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x‖ ^ 2 =
      ∑ j : Fin d,
        ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
          (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2 := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  have hmem_j : ∀ j : Fin d,
      MemLp (fun ξ ↦ fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ) 2 volume := by
    intro j
    refine MemLp.of_le_mul (c := 1) (Lp.memLp φfx)
      ((measurable_fracDiffSymbol d _).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx)) ?_
    filter_upwards [hφ] with ξ hφξ
    rw [one_mul, hφξ, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsq : ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ‖ ^ 2 ≤
        ‖genLaplaceSymbol d (2 * ν) ν ξ‖ ^ 2 := by
      calc
        ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ‖ ^ 2
            ≤ ∑ k ∈ Finset.univ,
                ‖fracDiffSymbol d (fun l ↦ if l = k then ν else 0) ξ‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun k : Fin d ↦ ‖fracDiffSymbol d (fun l ↦ if l = k then ν else 0) ξ‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = (psiTheta d (2 * ν) ξ) ^ ν := sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hν ξ
        _ = ‖genLaplaceSymbol d (2 * ν) ν ξ‖ ^ 2 := (norm_genLaplaceSymbol_sq d (2 * ν) ν ξ).symm
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hterm : ∀ j : Fin d,
      ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
        (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2 =
        ((2 * Real.pi) ^ d)⁻¹ *
          ∫ ξ, ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ * fx ξ‖ ^ 2 ∂volume := by
    intro j
    rw [norm_opLambda_sq_eq hfx hφ (hmem_j j).coeFn_toLp, norm_sq_Lp_two_eq_integral]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(hmem_j j).coeFn_toLp] with ξ hξ; rw [hξ]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← integral_finset_sum_real Finset.univ
    (fun j _ ↦ integrable_norm_sq_of_memLp (hmem_j j)),
    norm_opD_sq_eq hfx hφ hψ, norm_sq_Lp_two_eq_integral]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hφ] with ξ hφξ
  simp_rw [norm_mul, mul_pow, ← Finset.sum_mul, sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow hν ξ]
  rw [hφξ, norm_mul, mul_pow, norm_genLaplaceSymbol_sq]

/-- Sharp Carlson/Kolmogorov-type inequality (`\eqref{Sl2a}`) in terms of coordinate fractional
derivatives $D^{\nu e_j}$. -/
theorem norm_opLambda_genLaplace_le_sum_partial {d : ℕ} [NeZero d] {θ η ν : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ 2 * ν)
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x)
    {fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp 2 x fx) :
    ‖opLambda (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
      sharpConstGenLaplaceL2 d θ η (2 * ν) ν * ‖fx‖ ^ (1 - η / ν) *
        (∑ j : Fin d,
          ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
            (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
          (η / (2 * ν)) := by
  have hν : 0 < ν := hη.trans hην
  have hexp : (∑ j : Fin d, ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
      (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^ (η / (2 * ν)) =
      ‖opD (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x‖ ^ (η / ν) := by
    rw [← norm_opD_genLaplace_two_mul_sq_eq_sum hν hx,
      ← Real.rpow_natCast (‖opD _ _ 2 x‖) 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    congr 1; field_simp [hν.ne']
  rw [hexp]
  exact norm_opLambda_genLaplace_le hη hην hθ hθμ hx hfx

/-- **Corollary 2**: Specialization of Theorem 2 to $\mu = 2\nu$, expressing the
constraint norm via coordinate derivatives $D^{\nu e_j}$ (`\eqref{Sl2a}`). -/
theorem corollary_2_generalizedLaplace_L2_even {d : ℕ} [NeZero d] {θ η ν δ : ℝ}
    (hη : 0 < η) (hην : η < ν) (hθ : 0 < θ) (hθμ : θ ≤ 2 * ν) (hδ : 0 < δ) :
    optimalRecoveryError (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 δ =
      ENNReal.ofReal (optimalErrorGenLaplaceL2 d θ η (2 * ν) ν δ) ∧
    (∀ a : EuclideanSpace ℝ (Fin d) → ℂ,
      IsOptimalGenLaplaceMultiplier d θ η (2 * ν) ν δ a →
      methodError (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 δ
        (freqMultiplierRecoveryL2 d (genLaplaceSymbol d θ η) a) =
        optimalRecoveryError (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 δ) ∧
    IsOptimalGenLaplaceMultiplier d θ η (2 * ν) ν δ
      (canonicalGenLaplaceMultiplier d θ η (2 * ν) ν δ) ∧
    (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x →
      ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp 2 x fx →
        ‖opLambda (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
          sharpConstGenLaplaceL2 d θ η (2 * ν) ν * ‖fx‖ ^ (1 - η / ν) *
            (∑ j : Fin d,
              ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
                (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
              (η / (2 * ν))) ∧
    (∀ C < sharpConstGenLaplaceL2 d θ η (2 * ν) ν,
      ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          AdmissiblePoint (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x →
          ∀ fx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp 2 x fx →
            ‖opLambda (genLaplaceSymbol d (2 * ν) ν) (genLaplaceSymbol d θ η) 2 x‖ ≤
              C * ‖fx‖ ^ (1 - η / ν) *
                (∑ j : Fin d,
                  ‖opLambda (genLaplaceSymbol d (2 * ν) ν)
                    (fracDiffSymbol d (fun k ↦ if k = j then ν else 0)) 2 x‖ ^ 2) ^
                  (η / (2 * ν)))) := by
  have hν : 0 < ν := hη.trans hην
  refine ⟨optimalRecoveryError_genLaplace_L2 hη hην hθ hθμ hδ,
    fun _ ha ↦ methodError_freqMultiplierRecoveryL2_eq hη hην hθ hθμ hδ ha,
    isOptimalGenLaplaceMultiplier_canonical hη hην hθ hθμ hδ,
    fun _ hx _ hfx ↦ norm_opLambda_genLaplace_le_sum_partial hη hην hθ hθμ hx hfx, ?_⟩
  intro C hC hall
  refine sharpConstGenLaplaceL2_optimal hη hην hθ hθμ hC fun x hx fx hfx ↦ ?_
  have h1 := hall x hx fx hfx
  rw [← norm_opD_genLaplace_two_mul_sq_eq_sum hν hx,
    ← Real.rpow_natCast (‖opD _ _ 2 x‖) 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat] at h1
  have hexp : 2 * (η / (2 * ν)) = η / ν := by field_simp [hν.ne']
  rwa [hexp] at h1

end Corollary2

end Papers.arxiv_2404_03917

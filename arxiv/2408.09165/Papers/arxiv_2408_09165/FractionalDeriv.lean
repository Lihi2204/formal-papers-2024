module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Papers.arxiv_2408_09165.Lipschitz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laguerre and Bessel–Laguerre Fractional Derivatives on Lipschitz Spaces

Formalizes the normalization constants `c_λ^k` and `c_λ = c_λ^1`, the Laguerre fractional
derivative `D_λ^α` and Bessel–Laguerre fractional derivative
`𝒟_λ^α`, their eigenvalue identities on multivariate Laguerre
polynomials `L_k^α`, and their boundedness from `Lip_β(μ_α)` into `Lip_{β - λ}(μ_α)` for all
`0 < λ < β` and `∀ i, -1 < α i` (Theorems 4.2, 4.3, and 4.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.fracDerivConst`,
  `Papers.arxiv_2408_09165.integrableOn_fracDerivConst`,
  `Papers.arxiv_2408_09165.fracDerivConst_sign_pos`,
  `Papers.arxiv_2408_09165.integral_rpow_mul_exp_neg_sub_one_pow`: normalization constant `c_λ^k`,
  its integrability, sign `(-1)^k c_λ^k > 0`, and exponential scaling identity.
* `Papers.arxiv_2408_09165.fracDerivOrder`, `Papers.arxiv_2408_09165.laguerreFracDeriv`,
  `Papers.arxiv_2408_09165.besselLaguerreFracDeriv`,
  `Papers.arxiv_2408_09165.laguerreFracDeriv_eq_of_lt_one`,
  `Papers.arxiv_2408_09165.besselLaguerreFracDeriv_eq_of_lt_one`: definitions, first-order
  specializations, and binomial expansions.
* `Papers.arxiv_2408_09165.laguerreFracDeriv_laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.besselLaguerreFracDeriv_laguerrePolyMulti`: Laguerre polynomial
  eigenfunction equations `D_λ^α L_k^α = |k|^{λ/2} L_k^α` and
  `𝒟_λ^α L_k^α = (1 + √|k|)^λ L_k^α`.
* `Papers.arxiv_2408_09165.laguerreFracDeriv_bounded_lipschitz_of_pos`,
  `Papers.arxiv_2408_09165.besselLaguerreFracDeriv_bounded_lipschitz_of_pos`: unified
  boundedness theorems for all `0 < λ < β` and `∀ i, -1 < α i`.
* `Papers.arxiv_2408_09165.laguerreFracDeriv_bounded_lipschitz_of_lt_one`,
  `besselLaguerreFracDeriv_bounded_lipschitz_of_lt_one`, `laguerreFracDeriv_bounded_lipschitz`
  (`\label{thm4.4}` (i)), and `Papers.arxiv_2408_09165.besselLaguerreFracDeriv_bounded_lipschitz`
  (`\label{thm4.4}` (ii)).

## Source correspondence

* Section 4 (`main.tex:763-1259`): `\label{eq20}`, and `\label{eq37}`. Theorems 4.2, 4.3, and
  4.4 are proved in full generality
  for `∀ i, -1 < α i` (generalizing `α ∈ (-1/2, ∞)^d`).

## Formalization Notes

* The normalization constant `c_λ^k = ∫_0^∞ u^{-λ-1} (e^{-u} - 1)^k du` has sign `(-1)^k` (in
  particular, `c_λ = c_λ^1 < 0` for `0 < λ < 1`). In the intermediate upper bounds of the proofs
  (`main.tex:789-799, 1068, 1144`), the paper writes `1 / c_λ` and `1 / c_λ^k` without absolute
  values; the formalization uses the repaired positive factor `|c_λ^k|⁻¹ = ((-1)^k * c_λ^k)⁻¹`,
  while the operator definitions `\label{eq20}`, and `\label{eq24}`
  carry the exact signed constant `(c_λ^k)⁻¹`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Normalization Constants `c_λ^k` and Exponential Scaling -/

/-- The fractional-derivative normalization constant
`c_λ^k = ∫ u in (0, ∞), u ^ (-λ - 1) * (exp (-u) - 1) ^ k` (`main.tex:777, 863, 965-966`),
with `c_λ = fracDerivConst 1 λ`. -/
def fracDerivConst (k : ℕ) (lam : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k

/-- Definitional unfolding of `fracDerivConst`. -/
theorem fracDerivConst_def (k : ℕ) (lam : ℝ) :
    fracDerivConst k lam =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k := by rfl

private lemma abs_exp_neg_sub_one_le_self {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))), neg_sub]
  linarith [Real.add_one_le_exp (-u)]

private lemma abs_exp_neg_sub_one_le_one {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))), neg_sub]
  linarith [Real.exp_pos (-u)]

private lemma integrableOn_rpow_split_at {g : ℝ → ℝ} {t γ lam C₀ C₁ : ℝ}
    (ht : 0 < t) (hγ : 0 < γ) (hlam : 0 < lam)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) t, |g s| ≤ C₀ * s ^ (γ - 1))
    (h1 : ∀ s ∈ Set.Ioi t, |g s| ≤ C₁ * s ^ (-lam - 1)) :
    IntegrableOn g (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), |g s| ≤ C₀ * t ^ γ / γ + C₁ * t ^ (-lam) / lam := by
  have hi0_maj : IntegrableOn (fun s : ℝ ↦ C₀ * s ^ (γ - 1)) (Set.Ioo 0 t) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).2 (by linarith)).const_mul C₀
  have hi0 : IntegrableOn g (Set.Ioo 0 t) := hi0_maj.mono' (hmeas.mono_set Set.Ioo_subset_Ioi_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (Real.norm_eq_abs _).symm ▸ h0 s hs)
  have hi1_maj : IntegrableOn (fun s : ℝ ↦ C₁ * s ^ (-lam - 1)) (Set.Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul C₁
  have hi1_ioi : IntegrableOn g (Set.Ioi t) := hi1_maj.mono'
    (hmeas.mono_set (Set.Ioi_subset_Ioi ht.le))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (Real.norm_eq_abs _).symm ▸ h1 s hs)
  refine ⟨Set.Ioo_union_Ici_eq_Ioi ht ▸
    hi0.union ((integrableOn_Ici_iff_integrableOn_Ioi).2 hi1_ioi), ?_⟩
  have hbd0 : ∫ s in Set.Ioo (0 : ℝ) t, |g s| ≤ C₀ * t ^ γ / γ :=
    (setIntegral_mono_on hi0.abs hi0_maj measurableSet_Ioo h0).trans_eq (by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show (γ - 1) + 1 = γ by ring, Real.zero_rpow hγ.ne', sub_zero, mul_div_assoc'])
  have hbd1 : ∫ s in Set.Ici t, |g s| ≤ C₁ * t ^ (-lam) / lam := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    exact (setIntegral_mono_on hi1_ioi.abs hi1_maj measurableSet_Ioi h1).trans_eq (by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht,
        show -lam - 1 + 1 = -lam by ring,
        show -(t ^ (-lam)) / (-lam) = t ^ (-lam) / lam by ring, mul_div_assoc'])
  rw [← Set.Ioo_union_Ici_eq_Ioi ht]
  rw [setIntegral_union (Set.disjoint_left.mpr fun s (hs : s ∈ Set.Ioo 0 t) ht' ↦ hs.2.not_ge ht')
    measurableSet_Ici hi0.abs ((integrableOn_Ici_iff_integrableOn_Ioi).2 hi1_ioi).abs]
  exact add_le_add hbd0 hbd1

private lemma integrableOn_rpow_split {g : ℝ → ℝ} {γ lam C₀ C₁ : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |g s| ≤ C₀ * s ^ (γ - 1))
    (h1 : ∀ s ∈ Set.Ioi (1 : ℝ), |g s| ≤ C₁ * s ^ (-lam - 1)) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ s in Set.Ioi (0 : ℝ), |g s| ≤ C₀ / γ + C₁ / lam := by
  simpa using integrableOn_rpow_split_at one_pos hγ hlam hmeas h0 h1

/-- Integrability of the `c_λ^k` integrand on `(0, ∞)` when `1 ≤ k` and `0 < λ < k`. -/
theorem integrableOn_fracDerivConst {k : ℕ} (_hk : 1 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlamk : lam < (k : ℝ)) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k) (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ)) (fun u (hu : 0 < u) ↦
      ((ContinuousAt.rpow_const continuousAt_id (Or.inl hu.ne')).mul
        (((Real.continuous_exp.comp continuous_neg).continuousAt.sub
          continuousAt_const).pow k)).continuousWithinAt) measurableSet_Ioi
  refine (integrableOn_rpow_split (γ := (k : ℝ) - lam) (C₀ := 1) (C₁ := 1)
    (by linarith) hlam0 hmeas (fun u hu ↦ ?_) (fun u (hu : 1 < u) ↦ ?_)).1
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), abs_pow, one_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (abs_exp_neg_sub_one_le_self hu.1.le) k) (Real.rpow_nonneg hu.1.le _)).trans_eq ?_
    rw [← Real.rpow_natCast u k, ← Real.rpow_add hu.1]; congr 1; ring
  · have hu0 : 0 ≤ u := by linarith
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0 _), abs_pow, one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (abs_exp_neg_sub_one_le_one hu0) k) (Real.rpow_nonneg hu0 _)).trans_eq (by simp)

/-- Sign positivity of `(-1)^k * c_λ^k` for `1 ≤ k` and `0 < λ < k` (`c_λ^k` has sign
`(-1)^k`). -/
theorem fracDerivConst_sign_pos {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlamk : lam < (k : ℝ)) :
    0 < (-1 : ℝ) ^ k * fracDerivConst k lam := by
  rw [fracDerivConst_def, ← integral_const_mul]
  have heq : Set.EqOn
      (fun u : ℝ ↦ (-1 : ℝ) ^ k * (u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k))
      (fun u : ℝ ↦ u ^ (-lam - 1) * (1 - Real.exp (-u)) ^ k) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [mul_left_comm, ← mul_pow,
      show (-1 : ℝ) * (Real.exp (-u) - 1) = 1 - Real.exp (-u) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun u (hu : 0 < u) ↦ mul_nonneg (Real.rpow_nonneg hu.le _) (pow_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))) k)) (IntegrableOn.congr_fun
    ((integrableOn_fracDerivConst hk hlam0 hlamk).const_mul ((-1 : ℝ) ^ k))
    heq measurableSet_Ioi)).mpr ?_
  exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩)
    (measure_mono fun u (hu : 0 < u) ↦ ⟨(mul_pos (Real.rpow_pos_of_pos hu _)
      (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))) k)).ne', hu⟩)

/-- Nonvanishing of `fracDerivConst k λ` for `1 ≤ k` and `0 < λ < k`. -/
theorem fracDerivConst_ne_zero {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlamk : lam < (k : ℝ)) : fracDerivConst k lam ≠ 0 :=
  right_ne_zero_of_mul (fracDerivConst_sign_pos hk hlam0 hlamk).ne'

/-- Explicit sign-removed absolute value `|fracDerivConst k λ| = (-1)^k * fracDerivConst k λ`. -/
theorem abs_fracDerivConst_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlamk : lam < (k : ℝ)) : |fracDerivConst k lam| = (-1 : ℝ) ^ k * fracDerivConst k lam := by
  rw [← show |(-1 : ℝ) ^ k * fracDerivConst k lam| = |fracDerivConst k lam| by simp,
    abs_of_pos (fracDerivConst_sign_pos hk hlam0 hlamk)]

/-- For `0 < λ < 1`, the first-order normalization constant `c_λ = fracDerivConst 1 λ` is
strictly negative. -/
theorem fracDerivConst_one_neg {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    fracDerivConst 1 lam < 0 := by
  simpa using fracDerivConst_sign_pos (k := 1) le_rfl hlam0 (by simpa using hlam1)

private lemma rpow_mul_exp_neg_sub_one_pow_eq (k : ℕ) {lam a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    s ^ (-lam - 1) * (Real.exp (-a * s) - 1) ^ k =
      a ^ (lam + 1) * ((a * s) ^ (-lam - 1) * (Real.exp (-(a * s)) - 1) ^ k) := by
  have hpow : a ^ (lam + 1) * (a * s) ^ (-lam - 1) = s ^ (-lam - 1) := by
    rw [Real.mul_rpow ha.le hs.le, ← mul_assoc, ← Real.rpow_add ha,
      show lam + 1 + (-lam - 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [← mul_assoc, hpow, show -(a * s) = -a * s by ring]

/-- Integrability of `s ^ (-λ - 1) * (exp (-a * s) - 1) ^ k` on `(0, ∞)` for `a ≥ 0` and
`0 < λ < k`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_one_pow {k : ℕ} (hk : 1 ≤ k) {lam a : ℝ}
    (hlam0 : 0 < lam) (hlamk : lam < (k : ℝ)) (ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-lam - 1) * (Real.exp (-a * s) - 1) ^ k) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ))).congr_fun
      (fun s _ ↦ by simp [Nat.one_le_iff_ne_zero.mp hk]) measurableSet_Ioi
  · have hcomp : IntegrableOn (fun s : ℝ ↦ (a * s) ^ (-lam - 1) * (Real.exp (-(a * s)) - 1) ^ k)
        (Set.Ioi 0) := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k) 0 ha_pos).mpr
      (by simpa only [mul_zero] using integrableOn_fracDerivConst hk hlam0 hlamk)
    exact IntegrableOn.congr_fun (hcomp.const_mul (a ^ (lam + 1)))
      (fun s (hs : 0 < s) ↦ (rpow_mul_exp_neg_sub_one_pow_eq k ha_pos hs).symm) measurableSet_Ioi

/-- Scaling integral identity (`main.tex:770, 856, 969`): for `1 ≤ k`, `0 < λ < k`, and `0 ≤ a`,
`∫ s in (0, ∞), s ^ (-λ - 1) * (exp (-a * s) - 1) ^ k = a ^ λ * fracDerivConst k λ`. -/
theorem integral_rpow_mul_exp_neg_sub_one_pow {k : ℕ} (hk : 1 ≤ k) {lam a : ℝ} (hlam0 : 0 < lam)
    (_hlamk : lam < (k : ℝ)) (ha : 0 ≤ a) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * (Real.exp (-a * s) - 1) ^ k =
      a ^ lam * fracDerivConst k lam := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hlam0.ne', zero_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by simp [Nat.one_le_iff_ne_zero.mp hk]
  · rw [setIntegral_congr_fun measurableSet_Ioi
        (fun s (hs : 0 < s) ↦ rpow_mul_exp_neg_sub_one_pow_eq k ha_pos hs),
      integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ u ^ (-lam - 1) * (Real.exp (-u) - 1) ^ k) 0 ha_pos,
      mul_zero, smul_eq_mul, ← fracDerivConst_def, ← mul_assoc]
    congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add ha_pos, add_neg_cancel_right]

/-! ### 2. Laguerre and Bessel–Laguerre Fractional Derivatives -/

/-- The canonical fractional derivative difference order `k = ⌊λ⌋₊ + 1`, the smallest positive
integer strictly greater than `λ` (`main.tex:956`). -/
def fracDerivOrder (lam : ℝ) : ℕ := Nat.floor lam + 1

/-- Definitional unfolding of `fracDerivOrder`. -/
theorem fracDerivOrder_def (lam : ℝ) : fracDerivOrder lam = Nat.floor lam + 1 := by rfl

/-- `fracDerivOrder λ` coincides with `laguerreLipOrder λ`. -/
theorem fracDerivOrder_eq_laguerreLipOrder (lam : ℝ) :
    fracDerivOrder lam = laguerreLipOrder lam := by rw [fracDerivOrder_def, laguerreLipOrder_def]

/-- `0 < fracDerivOrder λ` for every `λ : ℝ`. -/
@[simp]
theorem fracDerivOrder_pos (lam : ℝ) : 0 < fracDerivOrder lam := Nat.succ_pos _

/-- `1 ≤ fracDerivOrder λ` for every `λ : ℝ`. -/
theorem one_le_fracDerivOrder (lam : ℝ) : 1 ≤ fracDerivOrder lam := fracDerivOrder_pos lam

/-- `λ < (fracDerivOrder λ : ℝ)` for every `λ : ℝ`. -/
theorem lt_fracDerivOrder (lam : ℝ) : lam < (fracDerivOrder lam : ℝ) := by
  rw [fracDerivOrder_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one lam

/-- For `λ < 1`, `fracDerivOrder λ = 1`. -/
theorem fracDerivOrder_eq_one {lam : ℝ} (hlam : lam < 1) : fracDerivOrder lam = 1 := by
  rw [fracDerivOrder_def, Nat.floor_eq_zero.mpr hlam]

/-- The Laguerre fractional derivative `D_λ^α f(x)` (`\label{eq20}`,
`main.tex:775, 958`), defined for `λ > 0` via `k = fracDerivOrder λ` and the forward difference
`Δ_s^k(P_·^α f x, 0)`. -/
def laguerreFracDeriv {d : ℕ} (α : Fin d → ℝ) (lam : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
      forwardDiff (fracDerivOrder lam) (fun u ↦ poissonLaguerreSemigroup α u f x) s 0

/-- Definitional unfolding of `laguerreFracDeriv`. -/
theorem laguerreFracDeriv_def {d : ℕ} (α : Fin d → ℝ) (lam : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    laguerreFracDeriv α lam f x =
      (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
          forwardDiff (fracDerivOrder lam) (fun u ↦ poissonLaguerreSemigroup α u f x) s 0 := by
  rfl

/-- The Bessel–Laguerre fractional derivative `𝒟_λ^α f(x)` (`\label{eq22}`,
`main.tex:860, 962`), defined via `k = fracDerivOrder λ` and the damped semigroup forward
difference `Δ_s^k(u ↦ e^{-u} P_u^α f x, 0)`. -/
def besselLaguerreFracDeriv {d : ℕ} (α : Fin d → ℝ) (lam : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
      forwardDiff (fracDerivOrder lam)
        (fun u ↦ Real.exp (-u) * poissonLaguerreSemigroup α u f x) s 0

/-- Definitional unfolding of `besselLaguerreFracDeriv`. -/
theorem besselLaguerreFracDeriv_def {d : ℕ} (α : Fin d → ℝ) (lam : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    besselLaguerreFracDeriv α lam f x =
      (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
          forwardDiff (fracDerivOrder lam)
            (fun u ↦ Real.exp (-u) * poissonLaguerreSemigroup α u f x) s 0 := by
  rfl

private def dampedLaguerreFracDeriv {d : ℕ} (c : ℝ) (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
      forwardDiff (fracDerivOrder lam)
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0

private lemma laguerreFracDeriv_eq_damped {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) : laguerreFracDeriv α lam f = dampedLaguerreFracDeriv 0 α lam f := by
  ext x; simp [laguerreFracDeriv_def, dampedLaguerreFracDeriv]

private lemma besselLaguerreFracDeriv_eq_damped {d : ℕ} (α : Fin d → ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    besselLaguerreFracDeriv α lam f = dampedLaguerreFracDeriv 1 α lam f := by
  ext x; simp [besselLaguerreFracDeriv_def, dampedLaguerreFracDeriv]

/-- First-order integral representation of `D_λ^α f(x)` for `λ < 1` (`\label{eq20}`,
`main.tex:774-776`): `D_λ^α f(x) = (c_λ)⁻¹ ∫_0^∞ s^{-λ-1} (P_s^α f(x) - f(x)) ds`. -/
theorem laguerreFracDeriv_eq_of_lt_one {d : ℕ} (α : Fin d → ℝ) {lam : ℝ} (hlam : lam < 1)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreFracDeriv α lam f x =
      (fracDerivConst 1 lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * (poissonLaguerreSemigroup α s f x - f x) := by
  rw [laguerreFracDeriv_def, fracDerivOrder_eq_one hlam]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [forwardDiff_one, zero_add, poissonLaguerreSemigroup_zero]

/-- First-order integral representation of `𝒟_λ^α f(x)` for `λ < 1` (`\label{eq22}`,
`main.tex:859-862`): `𝒟_λ^α f(x) = (c_λ)⁻¹ ∫_0^∞ s^{-λ-1} (e^{-s} P_s^α f(x) - f(x)) ds`. -/
theorem besselLaguerreFracDeriv_eq_of_lt_one {d : ℕ} (α : Fin d → ℝ) {lam : ℝ} (hlam : lam < 1)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    besselLaguerreFracDeriv α lam f x =
      (fracDerivConst 1 lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (-lam - 1) * (Real.exp (-s) * poissonLaguerreSemigroup α s f x - f x) := by
  rw [besselLaguerreFracDeriv_def, fracDerivOrder_eq_one hlam]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [forwardDiff_one, zero_add, neg_zero, Real.exp_zero, one_mul, poissonLaguerreSemigroup_zero]

/-- Binomial expansion (`\label{eq37}`, `main.tex:1173-1176, 1191-1192`) of the damped semigroup
forward difference at base point `t`. -/
theorem forwardDiff_exp_neg_mul_poissonLaguerreSemigroup {d : ℕ} (α : Fin d → ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ Real.exp (-u) * poissonLaguerreSemigroup α u f x) s t =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        Real.exp (-(t + ((k - j : ℕ) : ℝ) * s)) *
          poissonLaguerreSemigroup α (t + ((k - j : ℕ) : ℝ) * s) f x := by
  rw [forwardDiff_def]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Binomial expansion (`\label{eq37}`, `main.tex:1173-1176`) of `(e^{-s} P_s^α - I)^k f(x)`
at `t = 0`. -/
theorem forwardDiff_exp_neg_mul_poissonLaguerreSemigroup_zero {d : ℕ} (α : Fin d → ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (s : ℝ) :
    forwardDiff k (fun u ↦ Real.exp (-u) * poissonLaguerreSemigroup α u f x) s 0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        Real.exp (-(((k - j : ℕ) : ℝ) * s)) *
          poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * s) f x := by
  rw [forwardDiff_exp_neg_mul_poissonLaguerreSemigroup]; simp only [zero_add]

private lemma forwardDiff_exp_neg_mul_aux (c : ℝ) : ∀ (k : ℕ) (g : ℝ → ℝ) (s t : ℝ),
    forwardDiff k (fun u ↦ Real.exp (-c * u) * g u) s t =
      Real.exp (-c * t) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Real.exp (-c * ((j : ℝ) * s)) * (Real.exp (-c * s) - 1) ^ (k - j) *
          forwardDiff j g s t
  | 0, g, s, t => by simp
  | k + 1, g, s, t => by
      let a := Real.exp (-c * s)
      rw [forwardDiff_succ_eq_sub, forwardDiff_exp_neg_mul_aux c k g s (t + s),
        forwardDiff_exp_neg_mul_aux c k g s t,
        show Real.exp (-c * (t + s)) = Real.exp (-c * t) * a by
          dsimp [a]; rw [← Real.exp_add]; congr 1; ring,
        mul_assoc (Real.exp (-c * t)) a, ← mul_sub]
      congr 1
      let u₁ : ℕ → ℝ := fun j ↦
        Real.exp (-c * (((j + 1 : ℕ) : ℝ) * s)) * (a - 1) ^ (k - j) * forwardDiff (j + 1) g s t
      let u₀ : ℕ → ℝ := fun j ↦
        Real.exp (-c * ((j : ℝ) * s)) * (a - 1) ^ (k + 1 - j) * forwardDiff j g s t
      have hsplit : a * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            Real.exp (-c * ((j : ℝ) * s)) * (a - 1) ^ (k - j) * forwardDiff j g s (t + s) -
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            Real.exp (-c * ((j : ℝ) * s)) * (a - 1) ^ (k - j) * forwardDiff j g s t =
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * u₁ j) +
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * u₀ j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hej : a * Real.exp (-c * ((j : ℝ) * s)) =
            Real.exp (-c * (((j + 1 : ℕ) : ℝ) * s)) := by
          dsimp [a]; rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
        dsimp only [u₁, u₀]
        rw [show forwardDiff j g s (t + s) = forwardDiff (j + 1) g s t + forwardDiff j g s t by
            rw [forwardDiff_succ_eq_sub]; ring,
          show (a - 1) ^ (k + 1 - j) = (a - 1) ^ (k - j) * (a - 1) by
            rw [show k + 1 - j = k - j + 1 by omega, pow_succ]]
        linear_combination (k.choose j : ℝ) * (a - 1) ^ (k - j) * forwardDiff (j + 1) g s t * hej
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [u₁, u₀, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, mul_zero,
        Real.exp_zero, Nat.sub_zero, one_mul, forwardDiff_zero, Nat.choose_self, Nat.sub_self,
        pow_zero, mul_one]
      simp_rw [show ∀ j : ℕ, k + 1 - (j + 1) = k - j from fun j ↦ by omega]
      have hmid : ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) * u₁ j =
          (∑ j ∈ Finset.range k, (k.choose j : ℝ) * u₁ j) +
          ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * u₁ j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
      dsimp only [u₁, a] at hmid; simp only [mul_assoc] at hmid ⊢; rw [hmid]; ring

private lemma forwardDiff_exp_neg_mul_mul_eq_sum (c : ℝ) (k : ℕ) (g : ℝ → ℝ) (s : ℝ) :
    forwardDiff k (fun u ↦ Real.exp (-c * u) * g u) s 0 =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Real.exp (-c * ((j : ℝ) * s)) * (Real.exp (-c * s) - 1) ^ (k - j) *
          forwardDiff j g s 0 := by
  simpa using forwardDiff_exp_neg_mul_aux c k g s 0

/-- Splitting expansion of the damped forward difference (`main.tex:1155-1157`):
`Δ_s^k(u ↦ e^{-u} g u, 0) = ∑ j=0^k C(k, j) e^{-j s} (e^{-s} - 1)^{k-j} Δ_s^j(g, 0)`. -/
theorem forwardDiff_exp_neg_mul_eq_sum_forwardDiff (k : ℕ) (g : ℝ → ℝ) (s : ℝ) :
    forwardDiff k (fun u ↦ Real.exp (-u) * g u) s 0 =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * Real.exp (-((j : ℝ) * s)) * (Real.exp (-s) - 1) ^ (k - j) *
          forwardDiff j g s 0 := by
  simpa using forwardDiff_exp_neg_mul_mul_eq_sum 1 k g s

/-! ### 3. Eigenfunction Equations on Multivariate Laguerre Polynomials -/

private lemma dampedLaguerreFracDeriv_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (k : Fin d → ℕ)
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    dampedLaguerreFracDeriv c α lam (laguerrePolyMulti α k) x =
      (c + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) ^ lam * laguerrePolyMulti α k x := by
  set m := fracDerivOrder lam
  set b : ℝ := c + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)
  have hfd (s : ℝ) (hs : 0 < s) :
      forwardDiff m (fun u ↦ Real.exp (-c * u) *
          poissonLaguerreSemigroup α u (laguerrePolyMulti α k) x) s 0 =
        (Real.exp (-b * s) - 1) ^ m * laguerrePolyMulti α k x := by
    rw [forwardDiff_def]
    have hterm : ∀ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j *
          (Real.exp (-c * (0 + ((m - j : ℕ) : ℝ) * s)) *
            poissonLaguerreSemigroup α (0 + ((m - j : ℕ) : ℝ) * s) (laguerrePolyMulti α k) x) =
          ((-1 : ℝ) ^ j * (Real.exp (-b * s)) ^ (m - j) * (m.choose j : ℝ)) *
            laguerrePolyMulti α k x := fun j _ ↦ by
      rw [zero_add, poissonLaguerreSemigroup_laguerrePolyMulti hα
          (mul_nonneg (Nat.cast_nonneg _) hs.le) k hx, ← Real.exp_nat_mul]
      have hexp : Real.exp (-c * (((m - j : ℕ) : ℝ) * s)) *
          Real.exp (-(((m - j : ℕ) : ℝ) * s) * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) =
          Real.exp (((m - j : ℕ) : ℝ) * (-b * s)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [b]; ring
      linear_combination (m.choose j : ℝ) * (-1 : ℝ) ^ j * laguerrePolyMulti α k x * hexp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← add_pow (-1 : ℝ) (Real.exp (-b * s)) m, neg_add_eq_sub]
  rw [dampedLaguerreFracDeriv, setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) ↦
      show s ^ (-lam - 1) * forwardDiff m (fun u ↦ Real.exp (-c * u) *
            poissonLaguerreSemigroup α u (laguerrePolyMulti α k) x) s 0 =
          (s ^ (-lam - 1) * (Real.exp (-b * s) - 1) ^ m) * laguerrePolyMulti α k x by
        rw [hfd s hs, mul_assoc]), integral_mul_const,
    integral_rpow_mul_exp_neg_sub_one_pow (one_le_fracDerivOrder lam) hlam (lt_fracDerivOrder lam)
      (by positivity)]
  field_simp [fracDerivConst_ne_zero (one_le_fracDerivOrder lam) hlam (lt_fracDerivOrder lam)]

/-- Eigenfunction identity for the Laguerre fractional derivative (`main.tex:770, 969`):
for `∀ i, -1 < α i`, `0 < λ`, and `x ∈ (0, ∞)^d`,
`D_λ^α L_k^α(x) = |k|^{λ / 2} L_k^α(x)`. -/
theorem laguerreFracDeriv_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {lam : ℝ} (hlam : 0 < lam) (k : Fin d → ℕ) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreFracDeriv α lam (laguerrePolyMulti α k) x =
      ((∑ i : Fin d, k i : ℕ) : ℝ) ^ (lam / 2) * laguerrePolyMulti α k x := by
  rw [laguerreFracDeriv_eq_damped,
    dampedLaguerreFracDeriv_laguerrePolyMulti hα le_rfl hlam k hx, zero_add,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (1 / 2 : ℝ) * lam = lam / 2 by ring]

/-- Eigenfunction identity for the Bessel–Laguerre fractional derivative (`main.tex:856, 969`):
for `∀ i, -1 < α i`, `0 < λ`, and `x ∈ (0, ∞)^d`,
`𝒟_λ^α L_k^α(x) = (1 + √|k|)^λ L_k^α(x)`. -/
theorem besselLaguerreFracDeriv_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam : ℝ} (hlam : 0 < lam) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    besselLaguerreFracDeriv α lam (laguerrePolyMulti α k) x =
      (1 + Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) ^ lam * laguerrePolyMulti α k x := by
  rw [besselLaguerreFracDeriv_eq_damped]
  exact dampedLaguerreFracDeriv_laguerrePolyMulti hα zero_le_one hlam k hx

/-! ### 4. Joint Continuity, Measurability, and Simultaneous Semigroup Estimates -/

private lemma continuousAt_sum_finset {ι E M : Type*} [AddCommMonoid M] [TopologicalSpace E]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → E → M} {x : E}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma contDiffOn_iteratedDeriv_Ioi {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) :
    ∀ j : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv j g) (Set.Ioi 0)
  | 0 => by simpa using hg
  | j + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiffOn_iteratedDeriv_Ioi hg j).deriv_of_isOpen isOpen_Ioi (by simp)

private lemma rpow_anti_of_nonpos {a b e : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : e ≤ 0) :
    b ^ e ≤ a ^ e := by
  have he' : 0 ≤ -e := neg_nonneg.mpr he
  rw [show e = -(-e) by ring, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-e)) (Real.rpow_le_rpow ha.le hab he')

private lemma exp_neg_mul_pow_le_factorial {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    Real.exp (-r) * r ^ j ≤ (j ! : ℝ) := by
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (j ! : ℝ))).mp
    (Real.pow_div_factorial_le_exp r hr j)
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-r)).le).trans_eq
    (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

private lemma exp_neg_mul_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.exp (-a * b) ≤ 1 := by
  rw [neg_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hb))

private lemma aestronglyMeasurable_dampedShift_Ioi (c : ℝ) (k : ℕ) (w : ℕ → ℝ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (fun s ↦ ∑ j ∈ Finset.range (k + 1),
        w j * Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) * g (t + ((k - j : ℕ) : ℝ) * s))
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun s (hs : 0 < s) ↦
    ContinuousAt.continuousWithinAt (continuousAt_sum_finset _ fun j _ ↦ ?_)) measurableSet_Ioi
  exact (by fun_prop : ContinuousAt (fun r : ℝ ↦
      w j * Real.exp (-c * (((k - j : ℕ) : ℝ) * r))) s).mul
    ((hg.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by positivity)))).comp
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))

private lemma forwardDiff_exp_neg_mul_shift (c : ℝ) (k : ℕ) (g : ℝ → ℝ) (t s : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) * g (t + ((k - j : ℕ) : ℝ) * s) =
      Real.exp (c * t) * forwardDiff k (fun r ↦ Real.exp (-c * r) * g r) s t := by
  rw [forwardDiff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination -(k.choose j : ℝ) * (-1 : ℝ) ^ j * g (t + ((k - j : ℕ) : ℝ) * s) *
    (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (c * t) * Real.exp (-c * (t + ((k - j : ℕ) : ℝ) * s)) =
        Real.exp (-c * (((k - j : ℕ) : ℝ) * s)))

private lemma aestronglyMeasurable_laguerreHeatSemigroup_Ioi {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (laguerreMeasureMulti α)) (x : Fin d → ℝ) :
    AEStronglyMeasurable (fun s ↦ laguerreHeatSemigroup α s f x)
      (volume.restrict (Set.Ioi 0)) := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  have hm : AEStronglyMeasurable
      (fun q : ℝ × (Fin d → ℝ) ↦ laguerreHeatKernel α q.1 x q.2 * f q.2)
      ((volume.restrict (Set.Ioi 0)).prod (laguerreMeasureMulti α)) :=
    ((measurable_laguerreHeatKernel_prod α).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable.mul
      hf.comp_snd
  refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hm).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hs.not_ge h)]

private lemma continuousOn_poissonLaguerreSemigroup_joint {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ poissonLaguerreSemigroup α p.1 f p.2)
      (Set.Ioi 0 ×ˢ posOrthant d) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀ : 0 < t₀, hx₀⟩
  have hp₀ : (t₀, x₀) ∈ Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ posOrthant d :=
    ⟨⟨by linarith, by linarith⟩, hx₀⟩
  let M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  let F : (ℝ × (Fin d → ℝ)) → ℝ → ℝ := fun p s ↦
    subordinatorDensity p.1 s * laguerreHeatSemigroup α s f p.2
  have hmeas : ∀ᶠ p in 𝓝 (t₀, x₀),
      AEStronglyMeasurable (F p) (volume.restrict (Set.Ioi 0)) :=
    .of_forall fun p ↦ (measurable_subordinatorDensity p.1).aestronglyMeasurable.mul
      (aestronglyMeasurable_laguerreHeatSemigroup_Ioi hα hf.aestronglyMeasurable p.2)
  let maj : ℝ → ℝ := fun s ↦ (2 * t₀ / (2 * Real.sqrt Real.pi)) * M *
    (s ^ (-(1 / 2 + 1 : ℝ)) * Real.exp (-(t₀ ^ 2 / 16 / s)))
  have hmaj_int : IntegrableOn maj (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 1 / 2) (r := t₀ ^ 2 / 16)
      (by norm_num) (by positivity)).const_mul _
  have hbound : ∀ᶠ p in 𝓝 (t₀, x₀), ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ‖F p s‖ ≤ maj s := by
    filter_upwards [(isOpen_Ioo.prod (isOpen_posOrthant d)).mem_nhds hp₀] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (subordinatorDensity_nonneg p.1 s),
      subordinatorDensity_eq_of_pos (by linarith [hp.1.1]) hs]
    have hexp : Real.exp (-p.1 ^ 2 / (4 * s)) ≤ Real.exp (-(t₀ ^ 2 / 16 / s)) :=
      Real.exp_le_exp.mpr (by
        rw [neg_div, neg_le_neg_iff, show t₀ ^ 2 / 16 / s = (t₀ / 2) ^ 2 / (4 * s) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [hp.1.1]) (by positivity))
    rw [show -(3 / 2 : ℝ) = -(1 / 2 + 1 : ℝ) by norm_num]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp.1.2.le (by positivity)) (Real.rpow_nonneg hs.le _))
      hexp (Real.exp_pos _).le (by positivity)) (abs_laguerreHeatSemigroup_le_essSup hα hs hf hp.2)
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [maj]; ring)
  have hcont : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ContinuousAt (fun p ↦ F p s) (t₀, x₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact ((contDiffOn_subordinatorDensity_left hs).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds ht₀) |>.comp (continuousAt_fst : ContinuousAt Prod.fst (t₀, x₀))).mul
      (((continuousOn_laguerreHeatSemigroup hα hs hf).continuousAt
        ((isOpen_posOrthant d).mem_nhds hx₀)).comp
        (continuousAt_snd : ContinuousAt Prod.snd (t₀, x₀)))
  refine ContinuousAt.continuousWithinAt
    ((continuousAt_of_dominated hmeas hbound hmaj_int hcont).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_Ioo.prod (isOpen_posOrthant d)).mem_nhds hp₀] with p hp
  rw [poissonLaguerreSemigroup_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim ((by linarith [hp.1.1] : 0 < p.1).not_ge h)]

private lemma aestronglyMeasurable_rpow_mul_forwardDiff_damped {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (c : ℝ) (k : ℕ) (lam : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ p.1 ^ (-lam - 1) * forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f p.2) p.1 0)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))) := by
  rw [show (fun p : ℝ × (Fin d → ℝ) ↦ p.1 ^ (-lam - 1) * forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f p.2) p.1 0) =
      fun p ↦ p.1 ^ (-lam - 1) * ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ j * Real.exp (-c * (((k - j : ℕ) : ℝ) * p.1))) *
          poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * p.1) f p.2 from
    funext fun p ↦ by rw [forwardDiff_def]; congr 1
                      exact Finset.sum_congr rfl fun j _ ↦ by rw [zero_add]; ring]
  have hprod : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (posOrthant d)) =
      (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ posOrthant d) := Measure.prod_restrict _ _
  refine (hprod ▸ ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ) ×ˢ posOrthant d)
      (fun p hp ↦ (ContinuousAt.rpow_const continuousAt_fst (Or.inl hp.1.ne')).continuousWithinAt)
      (measurableSet_Ioi.prod (measurableSet_posOrthant d))).mul
    (Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with rfl | hjk
  · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, poissonLaguerreSemigroup_zero]
    exact ((hf.aestronglyMeasurable.mono_ac
      (volume_posOrthant_absolutelyContinuous hα)).comp_snd).const_mul _
  · have hcj : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        Real.exp (-c * (((k - j : ℕ) : ℝ) * p.1)))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))) :=
      (by fun_prop : Continuous fun p : ℝ × (Fin d → ℝ) ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        Real.exp (-c * (((k - j : ℕ) : ℝ) * p.1))).aestronglyMeasurable
    have hcont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦
        poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * p.1) f p.2) (Set.Ioi 0 ×ˢ posOrthant d) :=
      (continuousOn_poissonLaguerreSemigroup_joint hα hf).comp
        ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd) fun p hp ↦
          ⟨mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjk)) hp.1, hp.2⟩
    rw [hprod] at hcj ⊢
    exact hcj.mul (hcont.aestronglyMeasurable (measurableSet_Ioi.prod (measurableSet_posOrthant d)))

private lemma continuousOn_forwardDiff_poisson {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (m : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ContinuousOn (fun s ↦ forwardDiff m (fun u ↦ poissonLaguerreSemigroup α u f x) s 0)
      (Set.Ioi 0) := by
  rw [show (fun s ↦ forwardDiff m (fun u ↦ poissonLaguerreSemigroup α u f x) s 0) =
      fun s ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j *
        poissonLaguerreSemigroup α (((m - j : ℕ) : ℝ) * s) f x from
    funext fun s ↦ by rw [forwardDiff_def]; simp only [zero_add]]
  intro s (hs : 0 < s)
  refine ContinuousAt.continuousWithinAt (continuousAt_sum_finset _ fun j hj ↦ ?_)
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with rfl | hjm
  · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, poissonLaguerreSemigroup_zero]
    exact continuousAt_const
  · exact continuousAt_const.mul
      (((contDiffOn_poissonLaguerreSemigroup_left hα hf hx).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjm)) hs))).comp
        (continuousAt_const.mul continuousAt_id))

private lemma ae_forall_pos_abs_forwardDiff_poisson_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≠ 1) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α γ f) :
    ∀ᵐ x ∂laguerreMeasureMulti α,
      x ∈ posOrthant d ∧ |f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal ∧
        ∀ s > 0, |forwardDiff (laguerreLipOrder γ)
            (fun u ↦ poissonLaguerreSemigroup α u f x) s 0| ≤
          ((laguerreLipOrder γ : ℝ) / γ) * laguerreLipschitzConst α γ f * s ^ γ := by
  have hae_q : ∀ᵐ x ∂laguerreMeasureMulti α, ∀ q : ℚ, 0 < q →
      |forwardDiff (laguerreLipOrder γ) (fun u ↦ poissonLaguerreSemigroup α u f x) q 0| ≤
        ((laguerreLipOrder γ : ℝ) / γ) * laguerreLipschitzConst α γ f * (q : ℝ) ^ γ := by
    rw [ae_all_iff]; intro q; by_cases hq : 0 < q
    · rcases lt_or_gt_of_ne hγ₁ with hlt | hgt
      · filter_upwards [ae_abs_poissonLaguerreSemigroup_sub_le hα hγ₀ hlt hf
          (Rat.cast_pos.mpr hq)] with x hx _
        rw [laguerreLipOrder_eq_one hlt, forwardDiff_one, zero_add, poissonLaguerreSemigroup_zero,
          Nat.cast_one, one_div]
        simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hx
      · filter_upwards [ae_abs_forwardDiff_poissonLaguerreSemigroup_lip_le hα hgt hf
          (Rat.cast_pos.mpr hq)] with x hx _; exact hx
    · exact .of_forall fun _ hq' ↦ absurd hq' hq
  have hae_f : ∀ᵐ x ∂laguerreMeasureMulti α,
      |f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := laguerreMeasureMulti α)] with x hx
    rw [← eLpNorm_exponent_top hf.memLp.aestronglyMeasurable] at hx
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hf.memLp.eLpNorm_lt_top.ne hx
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α, hae_f, hae_q] with x hx hfx hqx
  refine ⟨hx, hfx, fun s hs ↦ ?_⟩
  choose q hq1 hq2 using fun n : ℕ ↦ exists_rat_btwn
    (show s < s + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hqtend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le)
  have hL := (((continuousOn_forwardDiff_poisson hα (laguerreLipOrder γ) hf.memLp hx).continuousAt
    (isOpen_Ioi.mem_nhds hs)).abs.tendsto).comp hqtend
  have hR : Tendsto (fun n : ℕ ↦
        ((laguerreLipOrder γ : ℝ) / γ) * laguerreLipschitzConst α γ f * (q n : ℝ) ^ γ)
      atTop (𝓝 (((laguerreLipOrder γ : ℝ) / γ) * laguerreLipschitzConst α γ f * s ^ γ)) :=
    (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id
      (Or.inl hs.ne'))).tendsto.comp hqtend
  exact le_of_tendsto_of_tendsto' hL hR fun n ↦ hqx (q n) (Rat.cast_pos.mp (lt_trans hs (hq1 n)))

private lemma ae_forall_pos_abs_forwardDiff_poisson_le_of_lip {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {γ beta : ℝ} (hγ₀ : 0 < γ) (hγbeta : γ < beta) (hγ₁ : γ ≠ 1)
    {j : ℕ} (hord : laguerreLipOrder γ = j) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      ∀ᵐ x ∂laguerreMeasureMulti α, ∀ s > 0,
        |forwardDiff j (fun u ↦ poissonLaguerreSemigroup α u f x) s 0| ≤
          C * laguerreLipschitzNorm α beta f * s ^ γ := by
  obtain ⟨C_e, hC_e, hpro⟩ := exists_laguerreLipschitzNorm_le_of_lt hα hγ₀ hγbeta
  have hjpos : (0 : ℝ) < (j : ℝ) := by rw [← hord]; exact_mod_cast laguerreLipOrder_pos γ
  refine ⟨((j : ℝ) / γ) * C_e, by positivity, fun {f} hf ↦ ?_⟩
  obtain ⟨hf_γ, hnorm_γ⟩ := hpro hf
  filter_upwards [ae_forall_pos_abs_forwardDiff_poisson_le hα hγ₀ hγ₁ hf_γ]
    with x ⟨_, _, hfd⟩ s hs
  have h1 := hfd s hs; rw [hord] at h1
  have hA := (laguerreLipschitzConst_le_laguerreLipschitzNorm α γ f).trans hnorm_γ
  have hsr : 0 ≤ s ^ γ := (Real.rpow_pos_of_pos hs γ).le
  exact h1.trans ((by gcongr : ((j : ℝ) / γ) * laguerreLipschitzConst α γ f * s ^ γ ≤
    ((j : ℝ) / γ) * (C_e * laguerreLipschitzNorm α beta f) * s ^ γ).trans_eq (by ring))

/-! ### 5. Fubini Representation and Time Differentiation Under the Integral -/

private lemma hasDerivAt_iteratedDeriv_poisson {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (iteratedDeriv k fun v ↦ poissonLaguerreSemigroup α v f x)
      (iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u) u := by
  have hg := contDiffOn_iteratedDeriv_Ioi (contDiffOn_poissonLaguerreSemigroup_left hα hf hx) k
  rw [iteratedDeriv_succ]
  exact ((hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt

private lemma eqOn_iteratedDeriv_Ioi_of_hasDerivAt' {F : ℕ → ℝ → ℝ}
    (hF : ∀ k : ℕ, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) :
    Set.EqOn (iteratedDeriv k (F 0)) (F k) (Set.Ioi 0) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro t ht
    have heq : iteratedDeriv k (F 0) =ᶠ[𝓝 t] F k :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hu ↦ ih hu
    rw [iteratedDeriv_succ, heq.deriv_eq, (hF k t ht).deriv]

private lemma iteratedDeriv_integral_rpow_mul {G : ℕ → ℝ → ℝ → ℝ} {k : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlamk : lam < (k : ℝ))
    (hderiv : ∀ m s, 0 < s → ∀ t > 0, HasDerivAt (fun u ↦ G m u s) (G (m + 1) t s) t)
    (hmeas : ∀ m t, 0 < t → AEStronglyMeasurable (fun s ↦ G m t s) (volume.restrict (Set.Ioi 0)))
    (hbd : ∀ m t₀, 0 < t₀ → ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), |G m t s| ≤ D₀ * s ^ k) ∧
      (∀ s ∈ Set.Ioi (1 : ℝ), ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), |G m t s| ≤ D₁)) :
    ∀ m : ℕ, ∀ t > 0,
      iteratedDeriv m (fun u ↦ ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G 0 u s) t =
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G m t s := by
  have hrpow : ∀ e C : ℝ, AEStronglyMeasurable (fun s : ℝ ↦ C * s ^ e)
      (volume.restrict (Set.Ioi 0)) := fun e C ↦ ContinuousOn.aestronglyMeasurable
    (s := Set.Ioi (0 : ℝ)) (fun s (hs : 0 < s) ↦ (continuousAt_const.mul
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hs.ne'))).continuousWithinAt)
    measurableSet_Ioi
  have hm_meas : ∀ m t, 0 < t →
      AEStronglyMeasurable (fun s ↦ s ^ (-lam - 1) * G m t s) (volume.restrict (Set.Ioi 0)) :=
    fun m t ht ↦ (by simpa only [one_mul] using hrpow (-lam - 1) 1 :
      AEStronglyMeasurable (fun s : ℝ ↦ s ^ (-lam - 1)) _).mul (hmeas m t ht)
  have hrpow_mul : ∀ {s D₀ y : ℝ}, 0 < s → |y| ≤ D₀ * s ^ k →
      s ^ (-lam - 1) * |y| ≤ D₀ * s ^ ((k : ℝ) - lam - 1) := fun {s D₀ y} hs h ↦
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)).trans_eq (by
      rw [← Real.rpow_natCast s k, ← mul_assoc, mul_comm (s ^ (-lam - 1)) D₀, mul_assoc,
        ← Real.rpow_add hs]; congr 2; ring)
  have hm_int : ∀ m t, 0 < t → IntegrableOn (fun s ↦ s ^ (-lam - 1) * G m t s) (Set.Ioi 0) := by
    intro m t ht; obtain ⟨D₀, D₁, _, _, hI0, hI1⟩ := hbd m t ht
    have htm : t ∈ Set.Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
    refine (integrableOn_rpow_split (γ := (k : ℝ) - lam) (C₀ := D₀) (C₁ := D₁) (by linarith)
      hlam0 (hm_meas m t ht) (fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        exact hrpow_mul hs.1 (hI0 s ⟨hs.1, hs.2.le⟩ t htm))
      (fun s (hs : 1 < s) ↦ by
        have hs0 : 0 < s := by linarith
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
        exact (mul_le_mul_of_nonneg_left (hI1 s hs t htm)
          (Real.rpow_nonneg hs0.le _)).trans_eq (mul_comm _ D₁))).1
  intro m t ht
  refine eqOn_iteratedDeriv_Ioi_of_hasDerivAt' (F := fun j u ↦
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G j u s) (fun j t₀ (ht₀ : 0 < t₀) ↦ ?_) m ht
  obtain ⟨D₀, D₁, hD₀, hD₁, hI0, hI1⟩ := hbd (j + 1) t₀ ht₀
  let maj : ℝ → ℝ := fun s ↦ Set.indicator (Set.Iic 1) (fun s ↦ D₀ * s ^ ((k : ℝ) - lam - 1)) s +
    Set.indicator (Set.Ioi 1) (fun s ↦ D₁ * s ^ (-lam - 1)) s
  have hmaj_int : IntegrableOn maj (Set.Ioi 0) :=
    (integrableOn_rpow_split (γ := (k : ℝ) - lam) (C₀ := D₀) (C₁ := D₁)
      (by linarith) hlam0 (((hrpow _ D₀).indicator measurableSet_Iic).add
        ((hrpow _ D₁).indicator measurableSet_Ioi))
      (fun s hs ↦ by
        rw [Pi.add_apply, Set.indicator_of_mem hs.2.le, Set.indicator_of_notMem (not_lt.mpr
          hs.2.le), add_zero, abs_of_nonneg (mul_nonneg hD₀ (Real.rpow_nonneg hs.1.le _))])
      (fun s (hs : 1 < s) ↦ by
        rw [Pi.add_apply, Set.indicator_of_notMem (not_le.mpr hs), Set.indicator_of_mem hs,
          zero_add, abs_of_nonneg (mul_nonneg hD₁ (Real.rpow_nonneg (by linarith) _))])).1
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ u ∈ Set.Ioo (t₀ / 2) (2 * t₀),
      ‖s ^ (-lam - 1) * G (j + 1) u s‖ ≤ maj s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _)]; dsimp only [maj]
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [Set.indicator_of_mem hs1, Set.indicator_of_notMem (not_lt.mpr hs1), add_zero]
      exact hrpow_mul hs (hI0 s ⟨hs, hs1⟩ u hu)
    · rw [Set.indicator_of_notMem hs1.not_ge, Set.indicator_of_mem hs1, zero_add]
      exact (mul_le_mul_of_nonneg_left (hI1 s hs1 u hu)
        (Real.rpow_nonneg hs.le _)).trans_eq (mul_comm _ D₁)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht₀) fun u hu ↦ hm_meas j u hu)
    (hm_int j t₀ ht₀) (hm_meas (j + 1) t₀ ht₀) h_bound hmaj_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) u hu
      exact (hderiv j s hs u (lt_trans (half_pos ht₀) hu.1)).const_mul _)).2

private lemma iteratedDeriv_iteratedDeriv_eq_add {g : ℝ → ℝ} :
    ∀ m n : ℕ, iteratedDeriv m (iteratedDeriv n g) = iteratedDeriv (n + m) g
  | 0, _ => by simp
  | m + 1, n => by
      ext r; rw [iteratedDeriv_succ, iteratedDeriv_iteratedDeriv_eq_add m n, ← iteratedDeriv_succ,
        Nat.add_assoc]

private lemma iteratedDeriv_exp_neg_mul (c : ℝ) (j : ℕ) (r : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ Real.exp (-c * u)) r = (-c) ^ j * Real.exp (-c * r) := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun u : ℝ ↦ Real.exp (-c * u)) =
      fun u ↦ (-c) ^ j * Real.exp (-c * u) from funext ih]
    exact (((by simpa using (hasDerivAt_id r).const_mul (-c) :
      HasDerivAt (fun u : ℝ ↦ -c * u) (-c) r).exp.const_mul ((-c) ^ j)).congr_deriv
      (by rw [pow_succ]; ring)).deriv

private lemma poissonLaguerreSemigroup_finset_sum {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {ι : Type*} (I : Finset ι) (t : ℝ) (g : ι → (Fin d → ℝ) → ℝ)
    (hg : ∀ i ∈ I, MemLp (g i) ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    MemLp (fun y ↦ ∑ i ∈ I, g i y) ⊤ (laguerreMeasureMulti α) ∧
      poissonLaguerreSemigroup α t (fun y ↦ ∑ i ∈ I, g i y) x =
        ∑ i ∈ I, poissonLaguerreSemigroup α t (g i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨MemLp.zero, by simpa using poissonLaguerreSemigroup_const_mul α t 0 (fun _ ↦ 1) x⟩
  | @insert j I hj ih =>
    obtain ⟨hImem, hIsum⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hjmem := hg j (Finset.mem_insert_self j I)
    refine ⟨(show (fun y ↦ ∑ i ∈ insert j I, g i y) = g j + fun y ↦ ∑ i ∈ I, g i y from
      funext fun y ↦ Finset.sum_insert hj) ▸ hjmem.add hImem, ?_⟩
    simp_rw [Finset.sum_insert hj]
    rw [poissonLaguerreSemigroup_add_fun hα t hjmem hImem hx, hIsum]

private lemma memLp_and_poissonLaguerreSemigroup_forwardDiff_damped {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (c : ℝ) (k : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    MemLp (fun y ↦ forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f y) s 0)
        ⊤ (laguerreMeasureMulti α) ∧
      poissonLaguerreSemigroup α t (fun y ↦ forwardDiff k
          (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f y) s 0) x =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) *
            poissonLaguerreSemigroup α (t + ((k - j : ℕ) : ℝ) * s) f x := by
  have heq : (fun y ↦ forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f y) s 0) =
      fun y ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ j * Real.exp (-c * (((k - j : ℕ) : ℝ) * s))) *
          poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * s) f y := by
    ext y; rw [forwardDiff_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [zero_add]; ring
  have hmem : ∀ j ∈ Finset.range (k + 1), MemLp (fun y ↦ ((k.choose j : ℝ) * (-1 : ℝ) ^ j *
      Real.exp (-c * (((k - j : ℕ) : ℝ) * s))) *
      poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * s) f y) ⊤ (laguerreMeasureMulti α) := by
    intro j _; simpa only [Pi.smul_def, smul_eq_mul] using
      (memLp_top_poissonLaguerreSemigroup hα (mul_nonneg (Nat.cast_nonneg _) hs) hf).const_smul
        ((k.choose j : ℝ) * (-1 : ℝ) ^ j * Real.exp (-c * (((k - j : ℕ) : ℝ) * s)))
  obtain ⟨hsum_mem, hsum_eq⟩ := poissonLaguerreSemigroup_finset_sum hα _ t _ hmem hx
  refine ⟨heq ▸ hsum_mem, ?_⟩
  rw [heq, hsum_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poissonLaguerreSemigroup_const_mul,
    poissonLaguerreSemigroup_add hα ht (mul_nonneg (Nat.cast_nonneg _) hs) hf hx, mul_assoc]

private lemma iteratedDeriv_poissonLaguerreSemigroup_dampedFracDeriv {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    (hfrac_mem : MemLp (dampedLaguerreFracDeriv c α lam f) ⊤ (laguerreMeasureMulti α))
    (hprod_int : ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      Integrable (Function.uncurry fun y s ↦ poissonLaguerreKernel α t x y *
        (s ^ (-lam - 1) * forwardDiff (fracDerivOrder lam)
          (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f y) s 0))
        ((volume.restrict (posOrthant d)).prod (volume.restrict (Set.Ioi 0))))
    (m : ℕ) {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    iteratedDeriv m
        (fun u ↦ poissonLaguerreSemigroup α u (dampedLaguerreFracDeriv c α lam f) x) t =
      (fracDerivConst (fracDerivOrder lam) lam)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) *
          (∑ j ∈ Finset.range (fracDerivOrder lam + 1),
            ((fracDerivOrder lam).choose j : ℝ) * (-1 : ℝ) ^ j *
              Real.exp (-c * (((fracDerivOrder lam - j : ℕ) : ℝ) * s)) *
              iteratedDeriv m (fun u ↦ poissonLaguerreSemigroup α u f x)
                (t + ((fracDerivOrder lam - j : ℕ) : ℝ) * s)) := by
  set k := fracDerivOrder lam
  let ux : ℝ → ℝ := fun v ↦ poissonLaguerreSemigroup α v f x
  have hux_j := fun j ↦ contDiffOn_iteratedDeriv_Ioi
    (contDiffOn_poissonLaguerreSemigroup_left hα hf hx) j
  let G : ℕ → ℝ → ℝ → ℝ := fun j u s ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
    (-1 : ℝ) ^ i * Real.exp (-c * (((k - i : ℕ) : ℝ) * s)) *
      iteratedDeriv j ux (u + ((k - i : ℕ) : ℝ) * s)
  have hfubini : ∀ u > 0, poissonLaguerreSemigroup α u (dampedLaguerreFracDeriv c α lam f) x =
      (fracDerivConst k lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G 0 u s := by
    intro u hu; rw [poissonLaguerreSemigroup_eq_setIntegral_kernel hα hu hfrac_mem hx]
    rw [setIntegral_congr_fun (measurableSet_posOrthant d) (fun y _ ↦ show
        poissonLaguerreKernel α u x y * dampedLaguerreFracDeriv c α lam f y =
          (fracDerivConst k lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), poissonLaguerreKernel α u x y *
            (s ^ (-lam - 1) * forwardDiff k
              (fun v ↦ Real.exp (-c * v) * poissonLaguerreSemigroup α v f y) s 0) by
        rw [dampedLaguerreFracDeriv, mul_left_comm, ← integral_const_mul]),
      integral_const_mul, integral_integral_swap (hprod_int hu hx)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    obtain ⟨hfd_mem, hfd_eq⟩ :=
      memLp_and_poissonLaguerreSemigroup_forwardDiff_damped hα c k hu.le hs.le hf hx
    rw [setIntegral_congr_fun (measurableSet_posOrthant d) (fun y _ ↦ mul_left_comm _ _ _),
      integral_const_mul, ← poissonLaguerreSemigroup_eq_setIntegral_kernel hα hu hfd_mem hx,
      hfd_eq]
    simp only [G, iteratedDeriv_zero]; rfl
  have hev : (fun u ↦ poissonLaguerreSemigroup α u (dampedLaguerreFracDeriv c α lam f) x) =ᶠ[𝓝 t]
      fun u ↦ (fracDerivConst k lam)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G 0 u s :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ hfubini u hu
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]; congr 1
  have hderiv : ∀ j s, 0 < s → ∀ u > 0, HasDerivAt (fun v ↦ G j v s) (G (j + 1) u s) u :=
    fun j s hs u hu ↦ HasDerivAt.fun_sum fun i _ ↦ by
      have hu_pos : 0 < u + ((k - i : ℕ) : ℝ) * s := by positivity
      simpa using ((hasDerivAt_iteratedDeriv_poisson hα hf hx j hu_pos).comp u
        ((hasDerivAt_id u).add_const _)).const_mul _
  have hmeas : ∀ j u, 0 < u →
      AEStronglyMeasurable (fun s ↦ G j u s) (volume.restrict (Set.Ioi 0)) := fun j u hu ↦
    aestronglyMeasurable_dampedShift_Ioi c k (fun i ↦ (k.choose i : ℝ) * (-1 : ℝ) ^ i)
      (hux_j j).continuousOn hu
  have hbd : ∀ j t₀, 0 < t₀ → ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioo (t₀ / 2) (2 * t₀), |G j u s| ≤ D₀ * s ^ k) ∧
      (∀ s ∈ Set.Ioi (1 : ℝ), ∀ u ∈ Set.Ioo (t₀ / 2) (2 * t₀), |G j u s| ≤ D₁) := by
    intro j t₀ ht₀; let M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
    obtain ⟨C_j, hC_j, hbd_j⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα j
    choose C_i hC_i hbd_i using fun i : ℕ ↦
      abs_iteratedDeriv_poissonLaguerreSemigroup_le hα (j + (k - i))
    let K_j : ℝ := ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * c ^ i * (C_i i / (t₀ / 2) ^ (j + (k - i)) * M)
    have hKj : 0 ≤ K_j := Finset.sum_nonneg fun i _ ↦ by have := hC_i i; positivity
    refine ⟨Real.exp (c * (2 * t₀)) * K_j, (2 : ℝ) ^ k * (C_j / (t₀ / 2) ^ j * M),
      by positivity, by positivity, fun s hs u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
    · have hsm_j : ContDiffOn ℝ k (fun r ↦ Real.exp (-c * r) * iteratedDeriv j ux r) (Set.Ioi 0) :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul
          ((hux_j j).of_le (WithTop.coe_le_coe.mpr le_top))
      have htail : ∀ w, u ≤ w →
          |iteratedDeriv k (fun r ↦ Real.exp (-c * r) * iteratedDeriv j ux r) w| ≤ K_j := by
        intro w hw; have hw_ge : t₀ / 2 ≤ w := le_trans hu.1.le hw; have hw0 : 0 < w := by linarith
        have hce : ContDiffAt ℝ k (fun r : ℝ ↦ Real.exp (-c * r)) w := by fun_prop
        have hcu : ContDiffAt ℝ k (iteratedDeriv j ux) w :=
          ((hux_j j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_Ioi.mem_nhds hw0)
        rw [show (fun r ↦ Real.exp (-c * r) * iteratedDeriv j ux r) =
            (fun r ↦ Real.exp (-c * r)) * iteratedDeriv j ux by rfl, iteratedDeriv_mul hce hcu]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [iteratedDeriv_exp_neg_mul, iteratedDeriv_iteratedDeriv_eq_add, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow, abs_neg, abs_of_nonneg hc,
          abs_of_pos (Real.exp_pos (-c * w))]
        have hbi := (hbd_i i hw0 hf hx).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (hC_i i).le (by positivity)
            (pow_le_pow_left₀ (by linarith) hw_ge _)) ENNReal.toReal_nonneg)
        have := (hC_i i).le
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (exp_neg_mul_le_one hc hw0.le)) (Nat.cast_nonneg _)) hbi (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      rw [show G j u s = Real.exp (c * u) *
            forwardDiff k (fun r ↦ Real.exp (-c * r) * iteratedDeriv j ux r) s u from
          forwardDiff_exp_neg_mul_shift c k (iteratedDeriv j ux) u s,
        abs_mul, abs_of_pos (Real.exp_pos _),
        forwardDiff_eq_iteratedIntervalIntegral (by linarith [hu.1]) hs.1.le hsm_j]
      exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2.le hc))
        (abs_iteratedIntervalIntegral_le hs.1.le htail k le_rfl)
        (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    · have hs0 : 0 < s := by linarith [show (1 : ℝ) < s from hs]
      dsimp only [G]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_le : ∑ i ∈ Finset.range (k + 1),
            |(k.choose i : ℝ) * (-1 : ℝ) ^ i * Real.exp (-c * (((k - i : ℕ) : ℝ) * s)) *
              iteratedDeriv j ux (u + ((k - i : ℕ) : ℝ) * s)| ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C_j / (t₀ / 2) ^ j * M) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : 0 ≤ ((k - i : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0.le
        have hw0 : 0 < u + ((k - i : ℕ) : ℝ) * s :=
          add_pos_of_pos_of_nonneg (by linarith [hu.1]) hcs
        have hbj := (hbd_j hw0 hf hx).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC_j.le (by positivity) (pow_le_pow_left₀ (by linarith)
            (by linarith [hu.1] : t₀ / 2 ≤ u + ((k - i : ℕ) : ℝ) * s) j)) ENNReal.toReal_nonneg)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
          abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_neg_mul_le_one hc hcs))
          hbj (abs_nonneg _) (Nat.cast_nonneg _)
      refine hsum_le.trans_eq ?_
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k
  exact iteratedDeriv_integral_rpow_mul hlam (lt_fracDerivOrder lam) hderiv hmeas hbd m t ht

/-! ### 6. Boundedness on Laguerre Lipschitz Spaces (Theorems 4.2, 4.3, 4.4) -/

private lemma natFloor_add_one_eq_of_lt {x : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hlo : ((k - 1 : ℕ) : ℝ) ≤ x) (hhi : x < (k : ℝ)) : laguerreLipOrder x = k := by
  rw [laguerreLipOrder_def, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr
    ⟨hlo, by rw [← Nat.cast_add_one (k - 1), Nat.sub_add_cancel hk1]; exact hhi⟩,
    Nat.sub_add_cancel hk1]

private lemma memLp_top_and_prod_integrable_of_ae_bound {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {F : (Fin d → ℝ) → ℝ → ℝ} (c_norm : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ F p.2 p.1)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))))
    (hae : ∀ᵐ x ∂laguerreMeasureMulti α,
      IntegrableOn (fun s ↦ F x s) (Set.Ioi 0) ∧ ∫ s in Set.Ioi (0 : ℝ), |F x s| ≤ B) :
    let op : (Fin d → ℝ) → ℝ := fun x ↦ c_norm⁻¹ * ∫ s in Set.Ioi (0 : ℝ), F x s
    MemLp op ⊤ (laguerreMeasureMulti α) ∧
      (eLpNorm op ⊤ (laguerreMeasureMulti α)).toReal ≤ |c_norm|⁻¹ * B ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
        Integrable (Function.uncurry fun y s ↦ poissonLaguerreKernel α t x y * F y s)
          ((volume.restrict (posOrthant d)).prod (volume.restrict (Set.Ioi 0))) := by
  intro op
  have hmeas_op : AEStronglyMeasurable op (laguerreMeasureMulti α) :=
    ((MeasureTheory.AEStronglyMeasurable.integral_prod_right' hmeas.prod_swap).const_mul
      c_norm⁻¹).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)
  have hae_norm : ∀ᵐ x ∂laguerreMeasureMulti α, ‖op x‖ ≤ |c_norm|⁻¹ * B := by
    filter_upwards [hae] with x ⟨_, hbd⟩
    dsimp only [op]; rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hn : |∫ s in Set.Ioi (0 : ℝ), F x s| ≤ ∫ s in Set.Ioi (0 : ℝ), |F x s| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ F x s)
    exact mul_le_mul_of_nonneg_left (hn.trans hbd) (inv_nonneg.mpr (abs_nonneg c_norm))
  have hle : eLpNorm op ⊤ (laguerreMeasureMulti α) ≤ ENNReal.ofReal (|c_norm|⁻¹ * B) := by
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using
      eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hmeas_op hae_norm
  refine ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg c_norm)) hB) hle,
    fun {t} ht {x} hx ↦ ?_⟩
  have hm : AEStronglyMeasurable
      (fun z : (Fin d → ℝ) × ℝ ↦ poissonLaguerreKernel α t x z.1 * F z.1 z.2)
      ((volume.restrict (posOrthant d)).prod (volume.restrict (Set.Ioi 0))) :=
    ((measurable_poissonLaguerreKernel α t x).aestronglyMeasurable.comp_fst).mul hmeas.prod_swap
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [(volume_posOrthant_absolutelyContinuous hα).ae_le hae] with y hy
    exact hy.1.const_mul _
  · refine ((integrableOn_poissonLaguerreKernel hα ht hx).mul_const B).mono'
      (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hm.norm) ?_
    filter_upwards [(volume_posOrthant_absolutelyContinuous hα).ae_le hae,
      ae_restrict_mem (measurableSet_posOrthant d)] with y hy hy_pos
    have hkn := poissonLaguerreKernel_nonneg hα t hx hy_pos
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ show
        ‖poissonLaguerreKernel α t x y * F y s‖ = poissonLaguerreKernel α t x y * |F y s| by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left hy.2 hkn

private lemma ae_integrableOn_dampedFracDeriv_and_bound {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {c lam beta : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      ∀ᵐ x ∂laguerreMeasureMulti α,
        IntegrableOn (fun s ↦ s ^ (-lam - 1) * forwardDiff (fracDerivOrder lam)
            (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0) (Set.Ioi 0) ∧
        ∫ s in Set.Ioi (0 : ℝ), |s ^ (-lam - 1) * forwardDiff (fracDerivOrder lam)
            (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0| ≤
          C * laguerreLipschitzNorm α beta f := by
  set k := fracDerivOrder lam
  have hk1 : 1 ≤ k := one_le_fracDerivOrder lam
  set eps : ℝ := min (1 / 4 : ℝ) (min ((beta - lam) / 2) (((k : ℝ) - lam) / 2))
  have heps : 0 < eps :=
    lt_min (by norm_num) (lt_min (by linarith) (by linarith [lt_fracDerivOrder lam]))
  have heps_14 : eps ≤ 1 / 4 := min_le_left _ _
  have heps_min := min_le_right (1 / 4 : ℝ) (min ((beta - lam) / 2) (((k : ℝ) - lam) / 2))
  have heps_beta : lam + eps < beta := by
    linarith [heps_min, min_le_left ((beta - lam) / 2) (((k : ℝ) - lam) / 2)]
  have heps_le_k_sub : lam + eps ≤ (k : ℝ) - eps := by
    linarith [heps_min, min_le_right ((beta - lam) / 2) (((k : ℝ) - lam) / 2)]
  have heps_k : lam + eps < (k : ℝ) := by linarith
  have hk_floor : ((k - 1 : ℕ) : ℝ) ≤ lam := Nat.floor_le hlam.le
  have hne1_k : lam + eps ≠ 1 := by
    rcases Nat.eq_or_lt_of_le hk1 with hk_eq | hk_gt
    · exact (by simpa [← hk_eq] using heps_k : lam + eps < 1).ne
    · have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      linarith
  obtain ⟨C_k, hC_k, hbd_k⟩ := ae_forall_pos_abs_forwardDiff_poisson_le_of_lip hα
    (by linarith : 0 < lam + eps) heps_beta hne1_k
    (natFloor_add_one_eq_of_lt hk1 (by linarith) heps_k)
  have hsub_exist : ∀ j : Fin (k - 1), ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ},
      IsLaguerreLipschitz α beta f → ∀ᵐ x ∂laguerreMeasureMulti α, ∀ s > 0,
        |forwardDiff ((j : ℕ) + 1) (fun u ↦ poissonLaguerreSemigroup α u f x) s 0| ≤
          C * laguerreLipschitzNorm α beta f * s ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - eps) := by
    intro j
    have hj_lam : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ lam :=
      (by exact_mod_cast j.isLt : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ)).trans hk_floor
    have hj1 : (1 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (j : ℕ)
    have hγ₁ : (((j : ℕ) + 1 : ℕ) : ℝ) - eps ≠ 1 := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · simp [hj0]; linarith
      · have : (2 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjpos
        linarith
    exact ae_forall_pos_abs_forwardDiff_poisson_le_of_lip hα (beta := beta)
      (by linarith) (by linarith) hγ₁ (natFloor_add_one_eq_of_lt (Nat.succ_pos _)
        (by simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; linarith) (by linarith))
  choose C_j hC_j hbd_j using hsub_exist
  let D₀ : ℝ := (k.choose 0 : ℝ) * c ^ k + (k.choose k : ℝ) * C_k +
    ∑ j : Fin (k - 1), (k.choose ((j : ℕ) + 1) : ℝ) * c ^ (k - ((j : ℕ) + 1)) * C_j j
  have hD₀ : 0 < D₀ := by
    have hsum_nn : 0 ≤ ∑ j : Fin (k - 1),
        (k.choose ((j : ℕ) + 1) : ℝ) * c ^ (k - ((j : ℕ) + 1)) * C_j j :=
      Finset.sum_nonneg fun j _ ↦ by have := hC_j j; positivity
    linarith [show 0 < (k.choose k : ℝ) * C_k by simpa using hC_k,
      show 0 ≤ (k.choose 0 : ℝ) * c ^ k by positivity]
  refine ⟨D₀ / eps + (2 : ℝ) ^ k / lam, by positivity, fun {f} hf ↦ ?_⟩
  have hae_sub : ∀ᵐ x ∂laguerreMeasureMulti α, ∀ j : Fin (k - 1), ∀ s > 0,
      |forwardDiff ((j : ℕ) + 1) (fun u ↦ poissonLaguerreSemigroup α u f x) s 0| ≤
        C_j j * laguerreLipschitzNorm α beta f * s ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - eps) :=
    ae_all_iff.mpr fun j ↦ hbd_j j hf
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α,
    ae_le_eLpNormEssSup (f := f) (μ := laguerreMeasureMulti α), hbd_k hf, hae_sub]
    with x hx hfx_e hfd_k hfd_sub
  have hfx : |f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
    rw [← eLpNorm_exponent_top hf.memLp.aestronglyMeasurable] at hfx_e
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hf.memLp.eLpNorm_lt_top.ne hfx_e
  have hN := laguerreLipschitzNorm_nonneg α beta f
  have hmeas : AEStronglyMeasurable (fun s ↦ s ^ (-lam - 1) * forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0)
      (volume.restrict (Set.Ioi 0)) := by
    rw [show (fun s ↦ s ^ (-lam - 1) * forwardDiff k
          (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0) =
        fun s ↦ s ^ (-lam - 1) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) *
          poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * s) f x from
      funext fun s ↦ by rw [forwardDiff_def]; congr 1
                        exact Finset.sum_congr rfl fun j _ ↦ by rw [zero_add]; ring]
    refine (ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ)) (fun s (hs : 0 < s) ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hs.ne')).continuousWithinAt)
      measurableSet_Ioi).mul (ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ))
        (fun s (hs : 0 < s) ↦ ContinuousAt.continuousWithinAt (continuousAt_sum_finset _ fun j hj
          ↦ ?_)) measurableSet_Ioi)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with rfl | hjk
    · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, poissonLaguerreSemigroup_zero]
      exact continuousAt_const
    · exact (by fun_prop : ContinuousAt (fun r : ℝ ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          Real.exp (-c * (((k - j : ℕ) : ℝ) * r))) s).mul
        (((contDiffOn_poissonLaguerreSemigroup_left hα hf.memLp hx).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjk)) hs))).comp
          (continuousAt_const.mul continuousAt_id))
  have h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |s ^ (-lam - 1) * forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0| ≤
      (D₀ * laguerreLipschitzNorm α beta f) * s ^ (eps - 1) := by
    intro s hs; have hs0 : 0 < s := hs.1
    let term : ℕ → ℝ := fun j ↦ |(k.choose j : ℝ) * Real.exp (-c * ((j : ℝ) * s)) *
      (Real.exp (-c * s) - 1) ^ (k - j) *
      forwardDiff j (fun u ↦ poissonLaguerreSemigroup α u f x) s 0|
    have hcoeff_s : ∀ j : ℕ, term j ≤ (k.choose j : ℝ) * c ^ (k - j) * s ^ (k - j) *
        |forwardDiff j (fun u ↦ poissonLaguerreSemigroup α u f x) s 0| := fun j ↦ by
      dsimp only [term]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.exp_pos _), abs_pow]
      have hsub1 : |Real.exp (-c * s) - 1| ^ (k - j) ≤ c ^ (k - j) * s ^ (k - j) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [neg_mul] using abs_exp_neg_sub_one_le_self (mul_nonneg hc hs0.le)) _
      exact (mul_le_mul (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (exp_neg_mul_le_one hc (mul_nonneg (Nat.cast_nonneg _) hs0.le))) hsub1
        (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) le_rfl (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hterm_k : term k ≤
        (k.choose k : ℝ) * C_k * laguerreLipschitzNorm α beta f * s ^ (lam + eps) :=
      (hcoeff_s k).trans (by simp only [Nat.sub_self, pow_zero, mul_one]; exact
        (mul_le_mul_of_nonneg_left (hfd_k s hs0) (Nat.cast_nonneg _)).trans_eq (by ring))
    have hterm0 : term 0 ≤
        (k.choose 0 : ℝ) * c ^ k * laguerreLipschitzNorm α beta f * s ^ (lam + eps) :=
      (hcoeff_s 0).trans (by
        have hsk : s ^ k ≤ s ^ (lam + eps) := (Real.rpow_natCast s k).symm ▸
          Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le (by linarith)
        simp only [Nat.sub_zero, forwardDiff_zero, poissonLaguerreSemigroup_zero]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hsk (by positivity))
          (hfx.trans (eLpNorm_toReal_le_laguerreLipschitzNorm α beta f)) (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
    have hterm_mid : ∑ j : Fin (k - 1), term ((j : ℕ) + 1) ≤
        (∑ j : Fin (k - 1), (k.choose ((j : ℕ) + 1) : ℝ) * c ^ (k - ((j : ℕ) + 1)) * C_j j) *
          laguerreLipschitzNorm α beta f * s ^ (lam + eps) := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have := hC_j j
      have hspow : s ^ (k - ((j : ℕ) + 1)) * s ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - eps) ≤
          s ^ (lam + eps) := by
        rw [← Real.rpow_natCast s (k - ((j : ℕ) + 1)), ← Real.rpow_add hs0,
          Nat.cast_sub (Nat.le_trans j.isLt (Nat.sub_le k 1)),
          show (k : ℝ) - (((j : ℕ) + 1 : ℕ) : ℝ) + ((((j : ℕ) + 1 : ℕ) : ℝ) - eps) =
            (k : ℝ) - eps by ring]
        exact Real.rpow_le_rpow_of_exponent_ge hs0 hs.2.le heps_le_k_sub
      refine (hcoeff_s ((j : ℕ) + 1)).trans ?_
      calc (k.choose ((j : ℕ) + 1) : ℝ) * c ^ (k - ((j : ℕ) + 1)) * s ^ (k - ((j : ℕ) + 1)) *
            |forwardDiff ((j : ℕ) + 1) (fun u ↦ poissonLaguerreSemigroup α u f x) s 0|
          ≤ (k.choose ((j : ℕ) + 1) : ℝ) * c ^ (k - ((j : ℕ) + 1)) * C_j j *
              laguerreLipschitzNorm α beta f *
                (s ^ (k - ((j : ℕ) + 1)) * s ^ ((((j : ℕ) + 1 : ℕ) : ℝ) - eps)) :=
            (mul_le_mul_of_nonneg_left (hfd_sub j s hs0) (by positivity)).trans_eq (by ring)
        _ ≤ _ := (mul_le_mul_of_nonneg_left hspow (by positivity)).trans_eq (by ring)
    have hfd_sum : |forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0| ≤
        (D₀ * laguerreLipschitzNorm α beta f) * s ^ (lam + eps) := by
      rw [forwardDiff_exp_neg_mul_mul_eq_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_range_succ]; change (∑ j ∈ Finset.range k, term j) + term k ≤ _
      nth_rw 1 [← Nat.sub_add_cancel hk1]
      rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range, add_comm (∑ j : Fin (k - 1), _)]
      exact (add_le_add (add_le_add hterm0 hterm_mid) hterm_k).trans_eq (by dsimp only [D₀]; ring)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
    refine (mul_le_mul_of_nonneg_left hfd_sum (Real.rpow_nonneg hs0.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hs0]; congr 2; ring
  have h1 : ∀ s ∈ Set.Ioi (1 : ℝ), |s ^ (-lam - 1) * forwardDiff k
        (fun u ↦ Real.exp (-c * u) * poissonLaguerreSemigroup α u f x) s 0| ≤
      ((2 : ℝ) ^ k * laguerreLipschitzNorm α beta f) * s ^ (-lam - 1) := by
    intro s (hs : 1 < s); have hs0 : 0 < s := by linarith
    have hgrid : ∀ j ≤ k, |Real.exp (-c * (0 + (j : ℝ) * s)) *
          poissonLaguerreSemigroup α (0 + (j : ℝ) * s) f x| ≤ laguerreLipschitzNorm α beta f := by
      intro j _; rw [zero_add, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hM := eLpNorm_toReal_le_laguerreLipschitzNorm α beta f
      refine (mul_le_mul (exp_neg_mul_le_one hc (mul_nonneg (Nat.cast_nonneg _) hs0.le)) ?_
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa [poissonLaguerreSemigroup_zero] using hfx.trans hM
      · exact (abs_poissonLaguerreSemigroup_le_essSup hα
          (mul_pos (Nat.cast_pos.mpr hj) hs0) hf.memLp hx).trans hM
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
    exact (mul_le_mul_of_nonneg_left (abs_forwardDiff_le_two_pow_mul (s := s) (t := 0) hgrid)
      (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)
  obtain ⟨hint, hbd⟩ := integrableOn_rpow_split heps hlam hmeas h0 h1
  exact ⟨hint, hbd.trans_eq (by ring)⟩

private lemma dampedLaguerreFracDeriv_bounded_lipschitz_of_pos {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {c lam beta : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (dampedLaguerreFracDeriv c α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (dampedLaguerreFracDeriv c α lam f) ≤
          C * laguerreLipschitzNorm α beta f := by
  set k := fracDerivOrder lam
  set n := laguerreLipOrder beta
  have hk1 : 1 ≤ k := one_le_fracDerivOrder lam
  have hk_lam : 0 < (k : ℝ) - lam := sub_pos.mpr (lt_fracDerivOrder lam)
  have hbetalam_pos : 0 < beta - lam := sub_pos.mpr hlambeta
  have hcabs_pos : 0 < |fracDerivConst k lam|⁻¹ :=
    inv_pos.mpr (abs_pos.mpr (fracDerivConst_ne_zero hk1 hlam (lt_fracDerivOrder lam)))
  obtain ⟨C_int, hC_int, hint_bd⟩ := ae_integrableOn_dampedFracDeriv_and_bound hα hc hlam hlambeta
  let C_inf : ℝ := |fracDerivConst k lam|⁻¹ * C_int
  choose C_j hC_jpos hbd_j using fun j : ℕ ↦
    exists_const_hasLaguerreDerivBound_of_isLaguerreLipschitz (d := d) hα (by linarith : 0 ≤ beta)
      (by push_cast; linarith [lt_laguerreLipOrder beta]) (k := n + (k - j))
  let K_loc : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (j ! : ℝ) * C_j j
  have hK_loc : 0 ≤ K_loc := Finset.sum_nonneg fun j _ ↦ by have := hC_jpos j; positivity
  let C_loc : ℝ := |fracDerivConst k lam|⁻¹ *
    (Real.exp c * K_loc / ((k : ℝ) - lam) + (2 : ℝ) ^ k / lam)
  have hC_loc : 0 ≤ C_loc := by positivity
  obtain ⟨C_rem, hC_rem, hrem⟩ := exists_const_hasLaguerreDerivBound_of_nhdsGT hα n hbetalam_pos.le
  obtain ⟨C_down, hC_down, hpro_down⟩ := exists_const_hasLaguerreDerivBound_le hα hbetalam_pos.le
    (by linarith [lt_laguerreLipOrder beta] : beta - lam < (n : ℝ))
    (lt_laguerreLipOrder (beta - lam))
  refine ⟨C_inf + C_down * (C_loc + C_rem * C_inf), by positivity, fun {f} hf ↦ ?_⟩
  obtain ⟨hmem_D, hnorm_D, hprod_int⟩ := memLp_top_and_prod_integrable_of_ae_bound hα
    (fracDerivConst k lam) (mul_nonneg hC_int.le (laguerreLipschitzNorm_nonneg α beta f))
    (aestronglyMeasurable_rpow_mul_forwardDiff_damped hα c k lam hf.memLp) (hint_bd hf)
  have hmem_D' : MemLp (dampedLaguerreFracDeriv c α lam f) ⊤ (laguerreMeasureMulti α) := hmem_D
  have hnorm_D' : (eLpNorm (dampedLaguerreFracDeriv c α lam f) ⊤ (laguerreMeasureMulti α)).toReal ≤
      C_inf * laguerreLipschitzNorm α beta f := hnorm_D.trans_eq (by dsimp only [C_inf]; ring)
  have hA_n : ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      |iteratedDeriv n (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤
        laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + beta) :=
    ((hasLaguerreDerivBound_def _ _ _ _ _).mp (hasLaguerreDerivBound_laguerreLipschitzConst hf)).2
  have hloc : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      |iteratedDeriv n (fun u ↦ poissonLaguerreSemigroup α u
          (dampedLaguerreFracDeriv c α lam f) x) t| ≤
        (C_loc * laguerreLipschitzConst α beta f) * t ^ (-(n : ℝ) + (beta - lam)) := by
    intro t ht x hx
    rw [iteratedDeriv_poissonLaguerreSemigroup_dampedFracDeriv hα hc hlam hf.memLp hmem_D'
      hprod_int n ht.1 hx, abs_mul, abs_inv]
    let ux_n : ℝ → ℝ := iteratedDeriv n (fun u ↦ poissonLaguerreSemigroup α u f x)
    have hux_smooth := contDiffOn_iteratedDeriv_Ioi
      (contDiffOn_poissonLaguerreSemigroup_left hα hf.memLp hx) n
    let G : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
      Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) * ux_n (t + ((k - j : ℕ) : ℝ) * s)
    let g : ℝ → ℝ := fun r ↦ Real.exp (-c * r) * ux_n r
    have hg_der : ∀ r ∈ Set.Ioi (0 : ℝ), |iteratedDeriv k g r| ≤
        (K_loc * laguerreLipschitzConst α beta f) * r ^ (-(k : ℝ) + (beta - n)) := by
      intro r hr
      have hcu : ContDiffAt ℝ k ux_n r :=
        (hux_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_Ioi.mem_nhds hr)
      rw [show g = (fun u ↦ Real.exp (-c * u)) * ux_n from rfl,
        iteratedDeriv_mul (by fun_prop : ContDiffAt ℝ k (fun u : ℝ ↦ Real.exp (-c * u)) r) hcu]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle_sum : ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) *
            iteratedDeriv j (fun u ↦ Real.exp (-c * u)) r * iteratedDeriv (k - j) ux_n r| ≤
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (j ! : ℝ) * C_j j *
            (laguerreLipschitzConst α beta f * r ^ (-(k : ℝ) + (beta - n))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [iteratedDeriv_exp_neg_mul, show iteratedDeriv (k - j) ux_n r =
            iteratedDeriv (n + (k - j)) (fun u ↦ poissonLaguerreSemigroup α u f x) r by
          dsimp only [ux_n]; rw [iteratedDeriv_iteratedDeriv_eq_add],
          abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow, abs_neg,
          abs_of_nonneg hc, abs_of_pos (Real.exp_pos (-c * r))]
        have hbd := ((hasLaguerreDerivBound_def _ _ _ _ _).mp (hbd_j j hf)).2 hr hx
        have hpow : Real.exp (-c * r) * c ^ j * r ^ (-((n + (k - j) : ℕ) : ℝ) + beta) ≤
            (j ! : ℝ) * r ^ (-(k : ℝ) + (beta - n)) := by
          rw [show -((n + (k - j) : ℕ) : ℝ) + beta = (j : ℝ) + (-(k : ℝ) + (beta - n)) by
              rw [Nat.cast_add, Nat.cast_sub hjk]; ring,
            Real.rpow_add hr, Real.rpow_natCast, ← mul_assoc, mul_assoc (Real.exp (-c * r)),
            ← mul_pow, show -c * r = -(c * r) by ring]
          exact mul_le_mul_of_nonneg_right (exp_neg_mul_pow_le_factorial (mul_nonneg hc hr.le) j)
            (Real.rpow_pos_of_pos hr _).le
        have hC_jnn := (hC_jpos j).le; have hAnn := laguerreLipschitzConst_nonneg α beta f
        exact ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k.choose j : ℝ) * C_j j *
            laguerreLipschitzConst α beta f by positivity)).trans_eq (by ring))
      exact hle_sum.trans_eq (by rw [← Finset.sum_mul]; dsimp only [K_loc]; ring)
    have hg_sm : ContDiffOn ℝ k g (Set.Ioi 0) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul
        (hux_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    have hmeas_s : AEStronglyMeasurable (fun s ↦ s ^ (-lam - 1) * G s)
        (volume.restrict (Set.Ioi 0)) :=
      (ContinuousOn.aestronglyMeasurable (s := Set.Ioi (0 : ℝ)) (fun s (hs : 0 < s) ↦
        (ContinuousAt.rpow_const continuousAt_id (Or.inl hs.ne')).continuousWithinAt)
        measurableSet_Ioi).mul (aestronglyMeasurable_dampedShift_Ioi c k
          (fun j ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j) hux_smooth.continuousOn ht.1)
    have h0 : ∀ s ∈ Set.Ioo (0 : ℝ) t, |s ^ (-lam - 1) * G s| ≤
        (Real.exp c * K_loc * laguerreLipschitzConst α beta f * t ^ (-(k : ℝ) + (beta - n))) *
          s ^ (((k : ℝ) - lam) - 1) := by
      intro s hs
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
        show G s = Real.exp (c * t) * forwardDiff k g s t from
          forwardDiff_exp_neg_mul_shift c k ux_n t s, abs_mul, abs_of_pos (Real.exp_pos (c * t))]
      have hfd := abs_forwardDiff_le_of_iteratedDeriv_le hk1
        (show beta - (n : ℝ) < (k : ℝ) by linarith [lt_laguerreLipOrder beta])
        hs.1 ht.1 hg_sm hg_der
      calc s ^ (-lam - 1) * (Real.exp (c * t) * |forwardDiff k g s t|)
          ≤ s ^ (-lam - 1) * (Real.exp c * (K_loc * laguerreLipschitzConst α beta f *
              s ^ k * t ^ (-(k : ℝ) + (beta - n)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr
              (by simpa using mul_le_mul_of_nonneg_left ht.2.le hc)) hfd (abs_nonneg _)
              (Real.exp_pos c).le) (Real.rpow_nonneg hs.1.le _)
        _ = Real.exp c * K_loc * laguerreLipschitzConst α beta f * t ^ (-(k : ℝ) + (beta - n)) *
              (s ^ (-lam - 1) * s ^ (k : ℝ)) := by
            rw [← Real.rpow_natCast s k]; ring
        _ = _ := by rw [← Real.rpow_add hs.1]; congr 2; ring
    have h1 : ∀ s ∈ Set.Ioi t, |s ^ (-lam - 1) * G s| ≤
        ((2 : ℝ) ^ k * laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + beta)) *
          s ^ (-lam - 1) := by
      intro s hs; have hs0 : 0 < s := lt_trans ht.1 hs
      have hG_le : |G s| ≤ (2 : ℝ) ^ k *
          (laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + beta)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_le : ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) * (-1 : ℝ) ^ j *
              Real.exp (-c * (((k - j : ℕ) : ℝ) * s)) * ux_n (t + ((k - j : ℕ) : ℝ) * s)| ≤
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
              (laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + beta)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcs : 0 ≤ ((k - j : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0.le
          have hrp := rpow_anti_of_nonpos ht.1 (by linarith : t ≤ t + ((k - j : ℕ) : ℝ) * s)
            (show -(n : ℝ) + beta ≤ 0 by linarith [lt_laguerreLipOrder beta])
          have hbd := (hA_n (add_pos_of_pos_of_nonneg ht.1 hcs) hx).trans
            (mul_le_mul_of_nonneg_left hrp (laguerreLipschitzConst_nonneg α beta f))
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
            abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_neg_mul_le_one hc hcs))
            hbd (abs_nonneg _) (Nat.cast_nonneg _)
        exact hsum_le.trans_eq
          (by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
      exact (mul_le_mul_of_nonneg_left hG_le (Real.rpow_nonneg hs0.le _)).trans_eq (by ring)
    obtain ⟨_, hsplit⟩ := integrableOn_rpow_split_at ht.1 hk_lam hlam hmeas_s h0 h1
    have hnorm : |∫ s in Set.Ioi (0 : ℝ), s ^ (-lam - 1) * G s| ≤
        ∫ s in Set.Ioi (0 : ℝ), |s ^ (-lam - 1) * G s| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s ↦ s ^ (-lam - 1) * G s)
    have hsum_eq : Real.exp c * K_loc * laguerreLipschitzConst α beta f *
          t ^ (-(k : ℝ) + (beta - n)) * t ^ ((k : ℝ) - lam) / ((k : ℝ) - lam) +
        (2 : ℝ) ^ k * laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + beta) * t ^ (-lam) /
          lam =
        (Real.exp c * K_loc / ((k : ℝ) - lam) + (2 : ℝ) ^ k / lam) *
          laguerreLipschitzConst α beta f * t ^ (-(n : ℝ) + (beta - lam)) := by
      rw [mul_assoc (Real.exp c * K_loc * laguerreLipschitzConst α beta f), ← Real.rpow_add ht.1,
        show -(k : ℝ) + (beta - n) + ((k : ℝ) - lam) = -(n : ℝ) + (beta - lam) by ring,
        mul_assoc ((2 : ℝ) ^ k * laguerreLipschitzConst α beta f), ← Real.rpow_add ht.1,
        show -(n : ℝ) + beta + -lam = -(n : ℝ) + (beta - lam) by ring]; ring
    exact (mul_le_mul_of_nonneg_left ((hnorm.trans hsplit).trans_eq hsum_eq) hcabs_pos.le).trans_eq
      (by dsimp only [C_loc]; ring)
  have hbd_n := hrem hmem_D' one_pos
    (mul_nonneg hC_loc (laguerreLipschitzConst_nonneg α beta f)) hloc
  rw [Real.one_rpow, div_one] at hbd_n
  have hbd_lip := hpro_down hmem_D' hbd_n
  refine ⟨(isLaguerreLipschitz_def _ _ _).mpr ⟨hmem_D', _, hbd_lip⟩, ?_⟩
  have hN := laguerreLipschitzNorm_nonneg α beta f
  have hmax_le : max (C_loc * laguerreLipschitzConst α beta f)
      (C_rem * (eLpNorm (dampedLaguerreFracDeriv c α lam f) ⊤ (laguerreMeasureMulti α)).toReal) ≤
      (C_loc + C_rem * C_inf) * laguerreLipschitzNorm α beta f := max_le
    ((mul_le_mul_of_nonneg_left (laguerreLipschitzConst_le_laguerreLipschitzNorm α beta f)
      hC_loc).trans (by nlinarith [show 0 ≤ C_rem * C_inf by positivity]))
    ((mul_le_mul_of_nonneg_left hnorm_D' hC_rem.le).trans (by nlinarith))
  rw [laguerreLipschitzNorm_def]
  linarith [(laguerreLipschitzConst_le hbd_lip).trans
    (mul_le_mul_of_nonneg_left hmax_le hC_down.le)]

/-- **Unified Theorem 4.2 / 4.4(i)**: for `∀ i, -1 < α i` (generalizing `α ∈ (-1/2, ∞)^d`)
and all `0 < λ < β`, the Laguerre fractional derivative `D_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β - λ}(μ_α)`. -/
theorem laguerreFracDeriv_bounded_lipschitz_of_pos {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 0 < lam) (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (laguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (laguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f := by
  obtain ⟨C, hC, h⟩ := dampedLaguerreFracDeriv_bounded_lipschitz_of_pos hα le_rfl hlam hlambeta
  exact ⟨C, hC, fun hf ↦ by simpa only [← laguerreFracDeriv_eq_damped] using h hf⟩

/-- **Unified Theorem 4.3 / 4.4(ii)**: for `∀ i, -1 < α i` (generalizing `α ∈ (-1/2, ∞)^d`)
and all `0 < λ < β`, the Bessel–Laguerre fractional derivative `𝒟_λ^α` is bounded from
`Lip_β(μ_α)` into `Lip_{β - λ}(μ_α)`. -/
theorem besselLaguerreFracDeriv_bounded_lipschitz_of_pos {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 0 < lam) (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (besselLaguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (besselLaguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f := by
  obtain ⟨C, hC, h⟩ :=
    dampedLaguerreFracDeriv_bounded_lipschitz_of_pos hα zero_le_one hlam hlambeta
  exact ⟨C, hC, fun hf ↦ by simpa only [← besselLaguerreFracDeriv_eq_damped] using h hf⟩

/-- **Theorem 4.2 (`\label{thm4.2}`, `main.tex:780-848`)**: for `∀ i, -1 < α i` (generalizing
`α ∈ (-1/2, ∞)^d`) and `0 < λ < β < 1`, `D_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β - λ}(μ_α)`. -/
theorem laguerreFracDeriv_bounded_lipschitz_of_lt_one {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 0 < lam) (hlambeta : lam < beta)
    (_hbeta : beta < 1) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (laguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (laguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f :=
  laguerreFracDeriv_bounded_lipschitz_of_pos hα hlam hlambeta

/-- **Theorem 4.3 (`\label{thm3.3}`, `main.tex:866-954`)**: for `∀ i, -1 < α i` (generalizing
`α ∈ (-1/2, ∞)^d`) and `0 < λ < β < 1`, `𝒟_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β - λ}(μ_α)`. -/
theorem besselLaguerreFracDeriv_bounded_lipschitz_of_lt_one {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 0 < lam) (hlambeta : lam < beta)
    (_hbeta : beta < 1) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (besselLaguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (besselLaguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f :=
  besselLaguerreFracDeriv_bounded_lipschitz_of_pos hα hlam hlambeta

/-- **Theorem 4.4(i) (`\label{thm4.4}`, `main.tex:973-1135`)**: for `∀ i, -1 < α i` (generalizing
`α ∈ (-1/2, ∞)^d`) and `1 ≤ λ < β`, `D_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β - λ}(μ_α)`. -/
theorem laguerreFracDeriv_bounded_lipschitz {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 1 ≤ lam) (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (laguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (laguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f :=
  laguerreFracDeriv_bounded_lipschitz_of_pos hα (by linarith) hlambeta

/-- **Theorem 4.4(ii) (`\label{thm4.4}`, `main.tex:973-1259`)**: for `∀ i, -1 < α i` (generalizing
`α ∈ (-1/2, ∞)^d`) and `1 ≤ λ < β`, `𝒟_λ^α` is bounded from `Lip_β(μ_α)` into
`Lip_{β - λ}(μ_α)`. -/
theorem besselLaguerreFracDeriv_bounded_lipschitz {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {lam beta : ℝ} (hlam : 1 ≤ lam) (hlambeta : lam < beta) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α beta f →
      IsLaguerreLipschitz α (beta - lam) (besselLaguerreFracDeriv α lam f) ∧
        laguerreLipschitzNorm α (beta - lam) (besselLaguerreFracDeriv α lam f) ≤
          C * laguerreLipschitzNorm α beta f :=
  besselLaguerreFracDeriv_bounded_lipschitz_of_pos hα (by linarith) hlambeta

end Papers.arxiv_2408_09165

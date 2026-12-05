module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PlanarPolar.Deriv
public import PaperLib.Analysis.Complex.PlanarPolar.Integral
public import PaperLib.Analysis.Complex.PlanarPolar.Winding
public import Papers.arxiv_2401_09948.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimization of Weighted Combined Energy on Concentric Annuli

This module formalizes the free-Lagrangian lower-bound method and establishes global energy
minimization of the weighted combined energy functional `𝔼_λ[h]` over admissible annulus
homeomorphisms `ℌ(𝔸₁, 𝔸₂)` for both `λ ≠ 1` (under the generalized `|w|^{-λ}`-Nitsche condition)
and the critical exponent `λ = 1`, following Section 3 of Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18).

All declarations live in `namespace Papers.arxiv_2401_09948`. Both real Bochner integral bounds
(`weightedCombinedEnergy`, under finite-energy integrability) and unconditional `ℝ≥0∞` Lebesgue
bounds (`weightedCombinedEnergyENNReal`, for arbitrary `IsAnnulusHomeo r R h`) are proved, along
with exact pointwise and integral deficit identities for uniqueness analysis.

## Main declarations

* `integrableOn_weightedCombinedEnergyDensity_iff_lt_top`,
  `integrableOn_norm_polarNormalDeriv_sq`, `integrableOn_norm_polarNormalDeriv`,
  `integrableOn_norm_polarTangentialDeriv_sq`, `integrableOn_norm_polarTangentialDeriv`:
  extraction of `L²` and `L¹` integrability of polar derivatives from finite weighted energy.
* `weightedCombinedEnergyDensity_sub_general_eq`, `weightedCombinedEnergyDensity_ge_quad`,
  `weightedCombinedEnergyDensity_ge_general`, `weightedCombinedEnergyDensity_sub_case1_eq`,
  `weightedCombinedEnergyDensity_ge_case1`, `setIntegral_case1_lowerBound_eq`,
  `weightedCombinedEnergyDensity_sub_case2_eq`, `weightedCombinedEnergyDensity_ge_case2`,
  `setIntegral_case2_lowerBound_eq`: free-Lagrangian pointwise bounds and residuals (`λ ≠ 1`).
* `weightedCombinedEnergy_ge_radialExtremal`, `weightedCombinedEnergyENNReal_ge_radialExtremal`,
  `isLeast_weightedCombinedEnergy_radialExtremal`,
  `isLeast_weightedCombinedEnergyENNReal_radialExtremal`: global minimization of `𝔼_λ[h]` (`λ ≠ 1`).
* `weightedCombinedEnergyDensity_one_ge_general`, `weightedCombinedEnergyDensity_one_sub_case1_eq`,
  `weightedCombinedEnergyDensity_one_ge_case1`, `weightedCombinedEnergyDensity_one_sub_case2_eq`,
  `weightedCombinedEnergyDensity_one_ge_case2`, `setIntegral_radialNormDeriv_sq_div_norm_sq_ge`,
  `setIntegral_complexJacobian_div_norm_sq`,
  `setIntegral_norm_polarTangentialDeriv_sq_div_norm_sq_ge`,
  `weightedCombinedEnergy_one_ge_logPowerExtremal`,
  `weightedCombinedEnergyENNReal_one_ge_logPowerExtremal`,
  `isLeast_weightedCombinedEnergy_one_logPowerExtremal`,
  `isLeast_weightedCombinedEnergyENNReal_one_logPowerExtremal`: critical-exponent (`λ = 1`) bounds
  and global minimization of `𝔼_1[h]`.

## Source correspondence

* Theorem 1.1(I) & display `(1.19)` in Section 1, and Section 3.1 displays `(3.1)`–`(3.6)` of
  `main.tex`: `weightedCombinedEnergyDensity_ge_general`, `weightedCombinedEnergyDensity_ge_case1`,
  `setIntegral_case1_lowerBound_eq`, `weightedCombinedEnergyDensity_ge_case2`,
  `setIntegral_case2_lowerBound_eq`, `weightedCombinedEnergy_ge_radialExtremal`,
  `weightedCombinedEnergyENNReal_ge_radialExtremal`,
  `isLeast_weightedCombinedEnergy_radialExtremal`,
  `isLeast_weightedCombinedEnergyENNReal_radialExtremal`.
* Theorem 1.1(II) & display `(1.20)` in Section 1, and Section 3.2 displays `(3.22)`–`(3.36)` of
  `main.tex`: `weightedCombinedEnergyDensity_one_ge_general`,
  `weightedCombinedEnergyDensity_one_ge_case1`, `setIntegral_radialNormDeriv_sq_div_norm_sq_ge`,
  `setIntegral_complexJacobian_div_norm_sq`, `weightedCombinedEnergyDensity_one_ge_case2`,
  `setIntegral_norm_polarTangentialDeriv_sq_div_norm_sq_ge`,
  `weightedCombinedEnergy_one_ge_logPowerExtremal`,
  `weightedCombinedEnergyENNReal_one_ge_logPowerExtremal`,
  `isLeast_weightedCombinedEnergy_one_logPowerExtremal`,
  `isLeast_weightedCombinedEnergyENNReal_one_logPowerExtremal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Integrability extraction from finite weighted combined energy -/

section Integrability

private lemma rpow_le_max_one_of_mem_Icc {R p τ : ℝ} (hτ : τ ∈ Icc 1 R) :
    τ ^ p ≤ max 1 (R ^ p) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ.1
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow hτ_pos.le hτ.2 hp).trans (le_max_right 1 (R ^ p))
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hτ.1 hp.le).trans (le_max_left 1 (R ^ p))

private lemma integrableOn_polar_sq_aux {c a b lam r R : ℝ} {h : ℂ → ℂ} {f : ℂ → ℝ}
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume)
    (hc : 0 < c)
    (hmeas : AEStronglyMeasurable (fun z : ℂ ↦ f z ^ 2) (volume.restrict (openAnnulusZero 1 r)))
    (hbound : ∀ z ∈ openAnnulusZero 1 r,
      c ^ 2 * f z ^ 2 ≤ weightedCombinedEnergyDensity a b lam h z * ‖h z‖ ^ (2 * lam)) :
    IntegrableOn (fun z : ℂ ↦ f z ^ 2) (openAnnulusZero 1 r) volume := by
  set M : ℝ := max 1 (R ^ (2 * lam))
  refine (hint.const_mul (M / c ^ 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
  have hhz_op : h z ∈ openAnnulusZero 1 R := hh.mapsTo_openAnnulusZero hz
  have hrpow_le : ‖h z‖ ^ (2 * lam) ≤ M := rpow_le_max_one_of_mem_Icc ⟨hhz_op.1.le, hhz_op.2.le⟩
  have hle_M : c ^ 2 * f z ^ 2 ≤ weightedCombinedEnergyDensity a b lam h z * M :=
    (hbound z hz).trans (mul_le_mul_of_nonneg_left hrpow_le
      (weightedCombinedEnergyDensity_nonneg a b lam h z))
  rw [Real.norm_of_nonneg (sq_nonneg _),
    show M / c ^ 2 * weightedCombinedEnergyDensity a b lam h z =
      weightedCombinedEnergyDensity a b lam h z * M / c ^ 2 by ring]
  exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by linarith)

private lemma integrableOn_norm_of_sq_integrableOn {r : ℝ} {f : ℂ → ℝ}
    (hsq : IntegrableOn (fun z : ℂ ↦ f z ^ 2) (openAnnulusZero 1 r) volume)
    (hmeas : AEStronglyMeasurable f (volume.restrict (openAnnulusZero 1 r))) :
    IntegrableOn f (openAnnulusZero 1 r) volume := by
  have h1 : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (openAnnulusZero 1 r) volume :=
    integrableOn_const (volume_openAnnulusZero_lt_top 1 r).ne
  refine (hsq.add h1).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]

/-- For an admissible annulus homeomorphism `h`, `weightedCombinedEnergyDensity a b lam h` is
Bochner-integrable on `openAnnulusZero 1 r` if and only if
`weightedCombinedEnergyENNReal a b lam r h < ⊤`. -/
theorem integrableOn_weightedCombinedEnergyDensity_iff_lt_top {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) (a b lam : ℝ) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume ↔
      weightedCombinedEnergyENNReal a b lam r h < ⊤ := by
  constructor
  · intro hint
    rw [← ofReal_weightedCombinedEnergy_eq hint]
    exact ENNReal.ofReal_lt_top
  · intro hlt
    refine ⟨hh.aestronglyMeasurable_weightedCombinedEnergyDensity a b lam, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∀ z : ℂ, ‖weightedCombinedEnergyDensity a b lam h z‖ₑ =
        ENNReal.ofReal (weightedCombinedEnergyDensity a b lam h z) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (weightedCombinedEnergyDensity_nonneg a b lam h z)]
    simp_rw [hcongr, ← weightedCombinedEnergyENNReal_def]
    exact hlt

/-- If `IsAnnulusHomeo r R h` has integrable `weightedCombinedEnergyDensity a b lam h` on
`openAnnulusZero 1 r` with `0 < a`, then `z ↦ ‖polarNormalDeriv h z‖ ^ 2` is integrable on
`openAnnulusZero 1 r`. -/
theorem integrableOn_norm_polarNormalDeriv_sq {a b lam r R : ℝ} {h : ℂ → ℂ} (ha : 0 < a)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume := by
  refine integrableOn_polar_sq_aux hh hint ha
    (((measurable_polarNormalDeriv h).norm.pow_const 2)).aestronglyMeasurable fun z hz ↦ ?_
  have hrpow_pos : 0 < ‖h z‖ ^ (2 * lam) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1) _
  rw [weightedCombinedEnergyDensity_apply, div_mul_cancel₀ _ hrpow_pos.ne']
  linarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖polarTangentialDeriv h z‖)]

/-- If `IsAnnulusHomeo r R h` has integrable `weightedCombinedEnergyDensity a b lam h` on
`openAnnulusZero 1 r` with `0 < a`, then `z ↦ ‖polarNormalDeriv h z‖` is integrable on
`openAnnulusZero 1 r`. -/
theorem integrableOn_norm_polarNormalDeriv {a b lam r R : ℝ} {h : ℂ → ℂ} (ha : 0 < a)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero 1 r) volume :=
  integrableOn_norm_of_sq_integrableOn (integrableOn_norm_polarNormalDeriv_sq ha hh hint)
    (measurable_polarNormalDeriv h).norm.aestronglyMeasurable

/-- If `IsAnnulusHomeo r R h` has integrable `weightedCombinedEnergyDensity a b lam h` on
`openAnnulusZero 1 r` with `0 < b`, then `z ↦ ‖polarTangentialDeriv h z‖ ^ 2` is integrable on
`openAnnulusZero 1 r`. -/
theorem integrableOn_norm_polarTangentialDeriv_sq {a b lam r R : ℝ} {h : ℂ → ℂ} (hb : 0 < b)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume := by
  refine integrableOn_polar_sq_aux hh hint hb
    (((measurable_polarTangentialDeriv h).norm.pow_const 2)).aestronglyMeasurable fun z hz ↦ ?_
  have hrpow_pos : 0 < ‖h z‖ ^ (2 * lam) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1) _
  rw [weightedCombinedEnergyDensity_apply, div_mul_cancel₀ _ hrpow_pos.ne']
  linarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖polarNormalDeriv h z‖)]

/-- If `IsAnnulusHomeo r R h` has integrable `weightedCombinedEnergyDensity a b lam h` on
`openAnnulusZero 1 r` with `0 < b`, then `z ↦ ‖polarTangentialDeriv h z‖` is integrable on
`openAnnulusZero 1 r`. -/
theorem integrableOn_norm_polarTangentialDeriv {a b lam r R : ℝ} {h : ℂ → ℂ} (hb : 0 < b)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r) volume :=
  integrableOn_norm_of_sq_integrableOn (integrableOn_norm_polarTangentialDeriv_sq hb hh hint)
    (measurable_polarTangentialDeriv h).norm.aestronglyMeasurable

end Integrability

/-! ### 2. General pointwise free-Lagrangian decomposition and inequality -/

section GeneralPointwiseInequality

/-- Exact unconditional algebraic decomposition of `weightedCombinedEnergyDensity` minus the
general free-Lagrangian lower expression for arbitrary real parameters `a, b, lam, p, q, A, B`. -/
theorem weightedCombinedEnergyDensity_sub_general_eq (a b lam p q A B : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b lam h z -
        (2 * (a ^ 2 - b ^ 2 * p ^ 2) * A * radialNormDeriv h z - (a ^ 2 - b ^ 2 * p ^ 2) * A ^ 2 +
          2 * (b ^ 2 - a ^ 2 * q ^ 2) * B * ‖h z‖ * angularPhaseDeriv h z -
          (b ^ 2 - a ^ 2 * q ^ 2) * B ^ 2 + 2 * a * b * p * q * complexJacobian h z) /
          ‖h z‖ ^ (2 * lam) =
      ((b * p * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖) ^ 2 +
        (a ^ 2 - b ^ 2 * p ^ 2) *
          ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
            (radialNormDeriv h z - A) ^ 2) +
        (b ^ 2 - a ^ 2 * q ^ 2) *
          ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
            (‖h z‖ * angularPhaseDeriv h z - B) ^ 2) +
        2 * a * b * p * q *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)) /
        ‖h z‖ ^ (2 * lam) := by
  rw [weightedCombinedEnergyDensity_apply, ← sub_div]; congr 1; ring

/-- Unconditional quadratic lower bound on `weightedCombinedEnergyDensity` for arbitrary real
weights `a, b, lam, p, q`. -/
theorem weightedCombinedEnergyDensity_ge_quad (a b lam p q : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    ((a ^ 2 - b ^ 2 * p ^ 2) * ‖polarNormalDeriv h z‖ ^ 2 +
        (b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
        2 * a * b * p * q * ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖) /
        ‖h z‖ ^ (2 * lam) ≤
      weightedCombinedEnergyDensity a b lam h z := by
  rw [weightedCombinedEnergyDensity_apply, ← sub_nonneg, ← sub_div]
  refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [show a ^ 2 * ‖polarNormalDeriv h z‖ ^ 2 + b ^ 2 * ‖polarTangentialDeriv h z‖ ^ 2 -
      ((a ^ 2 - b ^ 2 * p ^ 2) * ‖polarNormalDeriv h z‖ ^ 2 +
        (b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
        2 * a * b * p * q * ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖) =
      (b * p * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖) ^ 2 by ring]
  exact sq_nonneg _

private lemma radialNormDeriv_sq_le_norm_sq (h : ℂ → ℂ) (z : ℂ) :
    radialNormDeriv h z ^ 2 ≤ ‖polarNormalDeriv h z‖ ^ 2 := by
  rw [← sq_abs (radialNormDeriv h z)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_radialNormDeriv_le_norm_polarNormalDeriv h z) 2

private lemma norm_mul_angularPhaseDeriv_sq_le_norm_sq (h : ℂ → ℂ) (z : ℂ) :
    (‖h z‖ * angularPhaseDeriv h z) ^ 2 ≤ ‖polarTangentialDeriv h z‖ ^ 2 := by
  have habs : |‖h z‖ * angularPhaseDeriv h z| ≤ ‖polarTangentialDeriv h z‖ := by
    rw [abs_mul, abs_norm]; exact norm_mul_abs_angularPhaseDeriv_le h z
  rw [← sq_abs (‖h z‖ * angularPhaseDeriv h z)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- General pointwise free-Lagrangian lower bound on `weightedCombinedEnergyDensity` at `z ≠ 0`
whenever `0 ≤ a ^ 2 - b ^ 2 * p ^ 2`, `0 ≤ b ^ 2 - a ^ 2 * q ^ 2`, and `0 ≤ a * b * p * q`, for
arbitrary real auxiliary scalars `A, B`. -/
theorem weightedCombinedEnergyDensity_ge_general {a b lam p q : ℝ} (A B : ℝ) {h : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hp : 0 ≤ a ^ 2 - b ^ 2 * p ^ 2) (hq : 0 ≤ b ^ 2 - a ^ 2 * q ^ 2)
    (hpq : 0 ≤ a * b * p * q) :
    (2 * (a ^ 2 - b ^ 2 * p ^ 2) * A * radialNormDeriv h z - (a ^ 2 - b ^ 2 * p ^ 2) * A ^ 2 +
        2 * (b ^ 2 - a ^ 2 * q ^ 2) * B * ‖h z‖ * angularPhaseDeriv h z -
        (b ^ 2 - a ^ 2 * q ^ 2) * B ^ 2 + 2 * a * b * p * q * complexJacobian h z) /
        ‖h z‖ ^ (2 * lam) ≤
      weightedCombinedEnergyDensity a b lam h z := by
  rw [← sub_nonneg, weightedCombinedEnergyDensity_sub_general_eq]
  have h1 : 0 ≤ (a ^ 2 - b ^ 2 * p ^ 2) *
      ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) + (radialNormDeriv h z - A) ^ 2) :=
    mul_nonneg hp (add_nonneg (sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq h z)) (sq_nonneg _))
  have h2 : 0 ≤ (b ^ 2 - a ^ 2 * q ^ 2) *
      ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
        (‖h z‖ * angularPhaseDeriv h z - B) ^ 2) :=
    mul_nonneg hq (add_nonneg (sub_nonneg.mpr (norm_mul_angularPhaseDeriv_sq_le_norm_sq h z))
      (sq_nonneg _))
  have h3 : 0 ≤ 2 * a * b * p * q *
      (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) := by
    rw [show 2 * a * b * p * q = 2 * (a * b * p * q) by ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (complexJacobian_le_mul h hz))
  refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  linarith [sq_nonneg (b * p * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖)]

end GeneralPointwiseInequality

/-! ### 3. Non-critical exponent `λ ≠ 1`: Case 1 (`0 ≤ α`), Case 2 (`α ≤ 0`), and minimization -/

section NonCriticalCase

private lemma target_radicand_endpoints {b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R ≤ alpha) :
    0 ≤ b ^ 2 * (1 : ℝ) ^ (2 - 2 * lam) + alpha ∧
      0 ≤ b ^ 2 * R ^ (2 - 2 * lam) + alpha := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have h1 : b ^ 2 * (1 : ℝ) ^ (2 - 2 * lam) + alpha = b ^ 2 * (1 + alpha / b ^ 2) := by
    rw [Real.one_rpow, mul_one]; field_simp [hb.ne']
  have h2 : b ^ 2 * R ^ (2 - 2 * lam) + alpha =
      b ^ 2 * R ^ (2 - 2 * lam) * (1 + R ^ (2 * lam - 2) * alpha / b ^ 2) := by
    have hRexp : R ^ (2 - 2 * lam) * R ^ (2 * lam - 2) = 1 := by
      rw [← Real.rpow_add hR_pos, show 2 - 2 * lam + (2 * lam - 2) = 0 by ring, Real.rpow_zero]
    have hexp : b ^ 2 * R ^ (2 - 2 * lam) * (1 + R ^ (2 * lam - 2) * alpha / b ^ 2) =
        b ^ 2 * R ^ (2 - 2 * lam) + (b ^ 2 / b ^ 2) * (R ^ (2 - 2 * lam) * R ^ (2 * lam - 2)) *
          alpha := by ring
    rw [hexp, div_self (sq_pos_of_pos hb).ne', hRexp, one_mul, one_mul]
  refine ⟨h1 ▸ mul_nonneg (sq_nonneg b) (one_add_div_sq_nonneg hb hR hα),
    h2 ▸ mul_nonneg (mul_nonneg (sq_nonneg b) (Real.rpow_nonneg hR_pos.le _))
      (one_add_rpow_mul_div_sq_nonneg hb hR hα)⟩

/-- For `0 < b`, `1 ≤ R`, `alphaLowerBound b lam R ≤ alpha`, and `τ ∈ Icc 1 R`, the target
radicand `b ^ 2 * τ ^ (2 - 2 * lam) + alpha` is nonnegative. -/
theorem target_radicand_nonneg_of_mem_Icc {b lam R alpha τ : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R ≤ alpha) (hτ : τ ∈ Icc 1 R) :
    0 ≤ b ^ 2 * τ ^ (2 - 2 * lam) + alpha := by
  obtain ⟨he1, heR⟩ := target_radicand_endpoints hb hR hα
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ.1
  rcases le_or_gt 0 (2 - 2 * lam) with hexp | hexp
  · have := Real.rpow_le_rpow zero_le_one hτ.1 hexp; nlinarith [sq_nonneg b]
  · have hle : R ^ (2 - 2 * lam) ≤ τ ^ (2 - 2 * lam) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hR), Real.rpow_def_of_pos hτ_pos]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hτ_pos hτ.2) hexp.le)
    nlinarith [sq_nonneg b]

/-- For `0 < b`, `lam ≠ 1`, `1 < R`, `alphaLowerBound b lam R ≤ alpha`, and `τ ∈ Ioo 1 R`, the
target radicand `b ^ 2 * τ ^ (2 - 2 * lam) + alpha` is strictly positive. -/
theorem target_radicand_pos_of_mem_Ioo {b lam R alpha τ : ℝ} (hb : 0 < b) (hlam : lam ≠ 1)
    (hR : 1 < R) (hα : alphaLowerBound b lam R ≤ alpha) (hτ : τ ∈ Ioo 1 R) :
    0 < b ^ 2 * τ ^ (2 - 2 * lam) + alpha := by
  obtain ⟨he1, heR⟩ := target_radicand_endpoints hb hR.le hα
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ.1
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · have hlt_rpow : (1 : ℝ) ^ (2 - 2 * lam) < τ ^ (2 - 2 * lam) :=
      Real.rpow_lt_rpow zero_le_one hτ.1 (by linarith)
    nlinarith
  · have hlt_rpow : R ^ (2 - 2 * lam) < τ ^ (2 - 2 * lam) :=
      Real.rpow_lt_rpow_of_neg hτ_pos hτ.2 (by linarith)
    nlinarith

private lemma integral_sqrt_target_radicand_mul_rpow (a : ℝ) {b lam R alpha : ℝ} (hb : 0 < b)
    (hlam : lam ≠ 1) (hR : 1 < R) (hα : alphaLowerBound b lam R ≤ alpha) :
    ∫ τ in (1 : ℝ)..R, 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) * τ ^ (-lam) =
      (a / (b * (1 - lam))) *
        (b * R ^ (1 - lam) * √(b ^ 2 * R ^ (2 - 2 * lam) + alpha) - b * √(b ^ 2 + alpha) +
          alpha * Real.log ((b * R ^ (1 - lam) + √(b ^ 2 * R ^ (2 - 2 * lam) + alpha)) /
            (b + √(b ^ 2 + alpha)))) := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  set u : ℝ → ℝ := fun τ ↦ b * τ ^ (1 - lam)
  set V : ℝ → ℝ := fun τ ↦ √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha)
  set G : ℝ → ℝ := fun τ ↦ (a / (b * (1 - lam))) * (u τ * V τ + alpha * Real.log (u τ + V τ))
  have hu_pos : ∀ τ ∈ Icc 1 R, 0 < u τ := fun τ hτ ↦
    mul_pos hb (Real.rpow_pos_of_pos (zero_lt_one.trans_le hτ.1) _)
  have huV_pos : ∀ τ ∈ Icc 1 R, 0 < u τ + V τ := fun τ hτ ↦
    add_pos_of_pos_of_nonneg (hu_pos τ hτ) (Real.sqrt_nonneg _)
  have hu_cont : ContinuousOn u (Icc 1 R) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne')
  have hV_cont : ContinuousOn V (Icc 1 R) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne')).add continuousOn_const).sqrt
  have hG_cont : ContinuousOn G (Icc 1 R) :=
    continuousOn_const.mul ((hu_cont.mul hV_cont).add
      (continuousOn_const.mul ((hu_cont.add hV_cont).log fun τ hτ ↦ (huV_pos τ hτ).ne')))
  have hG_deriv : ∀ τ ∈ Ioo 1 R,
      HasDerivAt G (2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) * τ ^ (-lam)) τ := by
    intro τ hτ
    have hτ_cc : τ ∈ Icc 1 R := Ioo_subset_Icc_self hτ
    have hτ_pos : 0 < τ := zero_lt_one.trans hτ.1
    have hrad_pos : 0 < b ^ 2 * τ ^ (2 - 2 * lam) + alpha :=
      target_radicand_pos_of_mem_Ioo hb hlam hR hα hτ
    have hV_pos : 0 < V τ := Real.sqrt_pos.mpr hrad_pos
    have hu_d : HasDerivAt u (b * (1 * (1 - lam) * τ ^ (1 - lam - 1))) τ :=
      ((hasDerivAt_id τ).rpow_const (p := 1 - lam) (Or.inl hτ_pos.ne')).const_mul b
    have hrad_d : HasDerivAt (fun s ↦ b ^ 2 * s ^ (2 - 2 * lam) + alpha)
        (b ^ 2 * (1 * (2 - 2 * lam) * τ ^ (2 - 2 * lam - 1))) τ :=
      (((hasDerivAt_id τ).rpow_const (p := 2 - 2 * lam) (Or.inl hτ_pos.ne')).const_mul
        (b ^ 2)).add_const alpha
    have hV_d : HasDerivAt V
        (b ^ 2 * (1 * (2 - 2 * lam) * τ ^ (2 - 2 * lam - 1)) / (2 * V τ)) τ :=
      hrad_d.sqrt hrad_pos.ne'
    have htot := ((hu_d.mul hV_d).add ((hu_d.add hV_d).log (huV_pos τ hτ_cc).ne' |>.const_mul
      alpha)).const_mul (a / (b * (1 - lam)))
    change HasDerivAt G _ τ at htot
    refine htot.congr_deriv ?_
    have hexp2 : τ ^ (2 - 2 * lam - 1) = τ ^ (1 - lam) * τ ^ (-lam) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    have hu_sq : u τ ^ 2 = b ^ 2 * τ ^ (2 - 2 * lam) := by
      dsimp only [u]; rw [mul_pow, ← Real.rpow_natCast (τ ^ (1 - lam)) 2,
        ← Real.rpow_mul hτ_pos.le]; congr 2; ring
    have hV_sq : V τ ^ 2 = u τ ^ 2 + alpha := by rw [hu_sq]; exact Real.sq_sqrt hrad_pos.le
    rw [show 1 - lam - 1 = -lam by ring, hexp2,
      show b ^ 2 * (1 * (2 - 2 * lam) * (τ ^ (1 - lam) * τ ^ (-lam))) / (2 * V τ) =
        u τ * b * (1 - lam) * τ ^ (-lam) / V τ by dsimp only [u]; field_simp [hV_pos.ne']]
    have huV_ne : u τ + V τ ≠ 0 := (huV_pos τ hτ_cc).ne'
    change a / (b * (1 - lam)) *
        (b * (1 * (1 - lam) * τ ^ (-lam)) * V τ +
          u τ * (u τ * b * (1 - lam) * τ ^ (-lam) / V τ) +
          alpha * ((b * (1 * (1 - lam) * τ ^ (-lam)) +
            u τ * b * (1 - lam) * τ ^ (-lam) / V τ) / (u τ + V τ))) =
      2 * a * V τ * τ ^ (-lam)
    rw [← sub_eq_zero]
    field_simp [hb.ne', h1m, hV_pos.ne', huV_ne]
    calc a * τ ^ (-lam) *
          ((V τ ^ 2 + u τ ^ 2) * (u τ + V τ) + alpha * (V τ + u τ) -
            V τ ^ 2 * (u τ + V τ) * 2)
        = a * τ ^ (-lam) * (u τ + V τ) * ((u τ ^ 2 + alpha) - V τ ^ 2) := by ring
      _ = V τ * (u τ + V τ) * 0 := by rw [← hV_sq, sub_self, mul_zero, mul_zero]
  have hint : IntervalIntegrable
      (fun τ ↦ 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) * τ ^ (-lam)) volume 1 R :=
    ((continuousOn_const.mul hV_cont).mul
      (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
        Or.inl (zero_lt_one.trans_le hτ.1).ne')).intervalIntegrable_of_Icc hR.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_cont hG_deriv hint]
  dsimp only [G, u, V]
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]
  have hlog_sub : Real.log (b * R ^ (1 - lam) + √(b ^ 2 * R ^ (2 - 2 * lam) + alpha)) -
      Real.log (b + √(b ^ 2 + alpha)) =
      Real.log ((b * R ^ (1 - lam) + √(b ^ 2 * R ^ (2 - 2 * lam) + alpha)) /
        (b + √(b ^ 2 + alpha))) :=
    (Real.log_div (huV_pos R (right_mem_Icc.mpr hR.le)).ne'
      (by simpa [u, V] using (huV_pos 1 (left_mem_Icc.mpr hR.le)).ne')).symm
  linear_combination (a / (b * (1 - lam))) * alpha * hlog_sub

private lemma two_pi_mul_integral_sqrt_sub_log_eq_radialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    2 * Real.pi *
        (∫ τ in (1 : ℝ)..R,
          2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R) * τ ^ (-lam)) -
      2 * Real.pi * nitscheAlphaParam a b lam r R * Real.log r =
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) := by
  set α := nitscheAlphaParam a b lam r R
  have hα_ge : alphaLowerBound b lam R ≤ α := nitscheAlphaParam_ge ha hb hlam hr hR hN
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [integral_sqrt_target_radicand_mul_rpow a hb hlam hR hα_ge,
    weightedCombinedEnergy_radialExtremal ha hb hlam hr hR hN]
  have hV1 : √(b ^ 2 + α) = b * √(1 + α / b ^ 2) := by
    rw [show b ^ 2 + α = b ^ 2 * (1 + α / b ^ 2) by field_simp [hb.ne'],
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hVR1 : √(b ^ 2 * R ^ (2 - 2 * lam) + α) = b * √(R ^ (2 - 2 * lam) + α / b ^ 2) := by
    rw [show b ^ 2 * R ^ (2 - 2 * lam) + α = b ^ 2 * (R ^ (2 - 2 * lam) + α / b ^ 2) by
        field_simp [hb.ne'],
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hVR2 : √(b ^ 2 * R ^ (2 - 2 * lam) + α) =
      b * R ^ (1 - lam) * √(1 + R ^ (2 * lam - 2) * α / b ^ 2) := by
    have hRexp : R ^ (2 - 2 * lam) * R ^ (2 * lam - 2) = 1 := by
      rw [← Real.rpow_add hR_pos, show 2 - 2 * lam + (2 * lam - 2) = 0 by ring, Real.rpow_zero]
    have hRsq : (b * R ^ (1 - lam)) ^ 2 = b ^ 2 * R ^ (2 - 2 * lam) := by
      rw [mul_pow, ← Real.rpow_natCast (R ^ (1 - lam)) 2, ← Real.rpow_mul hR_pos.le]; congr 2; ring
    have hprod : b ^ 2 * R ^ (2 - 2 * lam) + α =
        (b * R ^ (1 - lam)) ^ 2 * (1 + R ^ (2 * lam - 2) * α / b ^ 2) := by
      rw [hRsq]
      calc b ^ 2 * R ^ (2 - 2 * lam) + α
          = b ^ 2 * R ^ (2 - 2 * lam) +
              (b ^ 2 / b ^ 2) * (R ^ (2 - 2 * lam) * R ^ (2 * lam - 2)) * α := by
                rw [div_self (sq_pos_of_pos hb).ne', hRexp, one_mul, one_mul]
        _ = (b ^ 2 * R ^ (2 - 2 * lam)) * (1 + R ^ (2 * lam - 2) * α / b ^ 2) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hquot_inv : (b * R ^ (1 - lam) + √(b ^ 2 * R ^ (2 - 2 * lam) + α)) /
      (b + √(b ^ 2 + α)) =
      (R ^ (lam - 1) * (1 + √(1 + α / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2)))⁻¹ := by
    rw [hV1, hVR2, inv_div]
    have hR_inv : R ^ (1 - lam) = (R ^ (lam - 1))⁻¹ := by
      rw [← Real.rpow_neg hR_pos.le]; congr 1; ring
    have hR_ne : R ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
    have h1u_ne : 1 + √(1 + α / b ^ 2) ≠ 0 := by positivity
    have h1v_ne : 1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2) ≠ 0 := by positivity
    rw [hR_inv]; field_simp [hb.ne', hR_ne, h1u_ne, h1v_ne]
  have hlog_r : Real.log r = ((lam - 1)⁻¹ * (a / b)) *
      Real.log (R ^ (lam - 1) * (1 + √(1 + α / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2))) := by
    have hlhs := congrArg Real.log (nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN).symm
    rwa [nitscheAlphaLHS_def, Real.log_rpow (by
      have := Real.rpow_pos_of_pos hR_pos (lam - 1); positivity)] at hlhs
  rw [hquot_inv, Real.log_inv, hlog_r, hVR1, hV1]
  generalize √(1 + α / b ^ 2) = u, √(R ^ (2 - 2 * lam) + α / b ^ 2) = w,
    Real.log (R ^ (lam - 1) * (1 + √(1 + α / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * α / b ^ 2))) = L
  field_simp [hb.ne', hμ, h1m]; ring

/-- Exact pointwise residual identity for Case 1 (`0 ≤ alpha`, `0 < a`, `0 < b`) at `z ≠ 0` with
`h z ≠ 0`. -/
theorem weightedCombinedEnergyDensity_sub_case1_eq {a b lam alpha : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ alpha) (hz : z ≠ 0) (hhz : h z ≠ 0) :
    weightedCombinedEnergyDensity a b lam h z -
        ((2 * a * alpha / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
            (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
          2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
            complexJacobian h z -
          alpha / ‖z‖ ^ 2) =
      ((b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
            ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
        (a ^ 2 * alpha / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
          ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
            (radialNormDeriv h z -
              √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2) +
        (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)) /
        ‖h z‖ ^ (2 * lam) := by
  have hρ_pos : 0 < ‖h z‖ := norm_pos_iff.mpr hhz
  have ht_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hrad_pos : 0 < b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb) (Real.rpow_pos_of_pos hρ_pos _)) hα
  set S := √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have hS_sq : S ^ 2 = b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha := Real.sq_sqrt hrad_pos.le
  set p := a * ‖h z‖ ^ (1 - lam) / S
  set q := b / a
  set A := S * ‖h z‖ ^ lam / (a * ‖z‖)
  have hgen := weightedCombinedEnergyDensity_sub_general_eq a b lam p q A 0 h z
  have hq0 : b ^ 2 - a ^ 2 * q ^ 2 = 0 := by dsimp only [q]; field_simp [ha.ne']; ring
  have haq : a * q = b := by dsimp only [q]; exact mul_div_cancel₀ b ha.ne'
  have hp_diff : a ^ 2 - b ^ 2 * p ^ 2 =
      a ^ 2 * alpha / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) := by
    have hρ_sq : (‖h z‖ ^ (1 - lam)) ^ 2 = ‖h z‖ ^ (2 - 2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
    dsimp only [p]; rw [div_pow, mul_pow, hρ_sq, hS_sq]; field_simp [hrad_pos.ne']; ring
  have hρ_2lam : (‖h z‖ ^ lam) ^ 2 = ‖h z‖ ^ (2 * lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
  have hρ_neg_lam : ‖h z‖ ^ lam / ‖h z‖ ^ (2 * lam) = ‖h z‖ ^ (-lam) := by
    rw [← Real.rpow_sub hρ_pos]; congr 1; ring
  have hρ_1_3lam : ‖h z‖ ^ (1 - lam) / ‖h z‖ ^ (2 * lam) = ‖h z‖ ^ (1 - 3 * lam) := by
    rw [← Real.rpow_sub hρ_pos]; congr 1; ring
  have hρ_2lam_ne : ‖h z‖ ^ (2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
  have hlhs_eq :
      (2 * (a ^ 2 - b ^ 2 * p ^ 2) * A * radialNormDeriv h z - (a ^ 2 - b ^ 2 * p ^ 2) * A ^ 2 +
        2 * (b ^ 2 - a ^ 2 * q ^ 2) * 0 * ‖h z‖ * angularPhaseDeriv h z -
        (b ^ 2 - a ^ 2 * q ^ 2) * 0 ^ 2 + 2 * a * b * p * q * complexJacobian h z) /
        ‖h z‖ ^ (2 * lam) =
      (2 * a * alpha / S) * (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
        2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / S) * complexJacobian h z - alpha / ‖z‖ ^ 2 := by
    rw [hq0, hp_diff, ← hS_sq]
    dsimp only [A, p, q]; rw [div_pow, mul_pow, mul_pow, hρ_2lam, ← hρ_neg_lam, ← hρ_1_3lam]
    field_simp [ha.ne', ht_ne, hS_pos.ne', hρ_2lam_ne]; ring
  rw [hlhs_eq, hq0, hp_diff, haq] at hgen
  rw [hgen]; congr 1; dsimp only [p, q]; field_simp [ha.ne', hS_pos.ne']; ring

/-- Case 1 (`0 ≤ alpha`) pointwise lower bound on `weightedCombinedEnergyDensity` at `z ≠ 0` when
`0 < a`, `0 < b`, and `h z ≠ 0`. -/
theorem weightedCombinedEnergyDensity_ge_case1 {a b lam alpha : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ alpha) (hz : z ≠ 0) (hhz : h z ≠ 0) :
    (2 * a * alpha / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
        (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
      2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
        complexJacobian h z -
      alpha / ‖z‖ ^ 2 ≤
      weightedCombinedEnergyDensity a b lam h z := by
  rw [← sub_nonneg, weightedCombinedEnergyDensity_sub_case1_eq ha hb hα hz hhz]
  have hρ_pos : 0 < ‖h z‖ := norm_pos_iff.mpr hhz
  have hrad_pos : 0 < b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb) (Real.rpow_pos_of_pos hρ_pos _)) hα
  have hS_pos : 0 < √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) := Real.sqrt_pos.mpr hrad_pos
  have h1 : 0 ≤ (a ^ 2 * alpha / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
      ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
        (radialNormDeriv h z -
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2) :=
    mul_nonneg (div_nonneg (by positivity) hrad_pos.le)
      (add_nonneg (sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq h z)) (sq_nonneg _))
  have h2 : 0 ≤ (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
      (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hρ_pos.le _)) hS_pos.le)
      (sub_nonneg.mpr (complexJacobian_le_mul h hz))
  refine div_nonneg ?_ (Real.rpow_nonneg hρ_pos.le _)
  linarith [sq_nonneg (b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)) *
    ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖)]

private lemma integrableOn_case1_lowerBound {a b lam r R alpha : ℝ} {h : ℂ → ℂ} (ha : 0 < a)
    (hb : 0 < b) (hα_nn : 0 ≤ alpha) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    let φ₁ : ℝ → ℝ := fun τ ↦ (2 * a * alpha / √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha)) * τ ^ (-lam)
    let φ₂ : ℝ → ℝ := fun τ ↦
      2 * a * b ^ 2 * (τ ^ (1 - 3 * lam) / √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha))
    let φ₃ : ℝ → ℝ := fun t ↦ alpha / t ^ 2
    ContinuousOn φ₁ (Icc 1 R) ∧ ContinuousOn φ₂ (Icc 1 R) ∧
      IntegrableOn (fun z : ℂ ↦ φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖)
        (openAnnulusZero 1 r) volume ∧
      IntegrableOn (fun z : ℂ ↦ φ₂ ‖h z‖ * complexJacobian h z) (openAnnulusZero 1 r) volume ∧
      IntegrableOn (fun z : ℂ ↦ φ₃ ‖z‖) (openAnnulusZero 1 r) volume := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hS_cont : ContinuousOn (fun τ ↦ √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha)) (Icc 1 R) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne')).add continuousOn_const).sqrt
  have hS_ne : ∀ τ ∈ Icc 1 R, √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) ≠ 0 := fun τ hτ ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hτ.1) _)) hα_nn)).ne'
  have hφ₁_cont : ContinuousOn
      (fun τ ↦ (2 * a * alpha / √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha)) * τ ^ (-lam)) (Icc 1 R) :=
    (continuousOn_const.div hS_cont hS_ne).mul
      (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦ Or.inl (zero_lt_one.trans_le hτ.1).ne')
  have hφ₂_cont : ContinuousOn
      (fun τ ↦ 2 * a * b ^ 2 * (τ ^ (1 - 3 * lam) / √(b ^ 2 * τ ^ (2 - 2 * lam) + alpha)))
      (Icc 1 R) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne').div hS_cont hS_ne)
  have hφ₃_cont : ContinuousOn (fun t : ℝ ↦ alpha / t ^ 2) (Icc 1 r) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
      (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne'
  exact ⟨hφ₁_cont, hφ₂_cont,
    integrableOn_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one
      hh.differentiableOn_openAnnulusZero
      (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R))
      hφ₁_cont (integrableOn_norm_polarNormalDeriv ha hh hint),
    ((integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff hh.bijOn_openAnnulusZero
      hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg).mpr
      (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hR.le hφ₂_cont)).congr_fun
      (fun _ _ ↦ mul_comm _ _) (measurableSet_openAnnulusZero 1 r),
    integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le hφ₃_cont⟩

/-- Exact annular integral evaluation of the Case 1 (`0 ≤ nitscheAlphaParam a b lam r R`) lower
density over `openAnnulusZero 1 r`, yielding `weightedCombinedEnergy` of `radialExtremal`. -/
theorem setIntegral_case1_lowerBound_eq {a b lam r R : ℝ} {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hα_nn : 0 ≤ nitscheAlphaParam a b lam r R) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    ∫ z in openAnnulusZero 1 r,
        ((2 * a * nitscheAlphaParam a b lam r R /
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R)) *
            (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
          2 * a * b ^ 2 *
            (‖h z‖ ^ (1 - 3 * lam) /
              √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R)) *
            complexJacobian h z -
          nitscheAlphaParam a b lam r R / ‖z‖ ^ 2) =
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  set φ₁ : ℝ → ℝ := fun τ ↦ (2 * a * α / √(b ^ 2 * τ ^ (2 - 2 * lam) + α)) * τ ^ (-lam)
  set φ₂ : ℝ → ℝ := fun τ ↦ 2 * a * b ^ 2 * (τ ^ (1 - 3 * lam) / √(b ^ 2 * τ ^ (2 - 2 * lam) + α))
  set φ₃ : ℝ → ℝ := fun t ↦ α / t ^ 2
  obtain ⟨hφ₁_cont, hφ₂_cont, hint₁, hint₂, hint₃⟩ :=
    integrableOn_case1_lowerBound (lam := lam) ha hb hα_nn hh hint
  have hrew : EqOn
      (fun z : ℂ ↦ (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
        2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          complexJacobian h z - α / ‖z‖ ^ 2)
      (fun z : ℂ ↦ (φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖ + φ₂ ‖h z‖ * complexJacobian h z) -
        φ₃ ‖z‖) (openAnnulusZero 1 r) := fun z _ ↦ by dsimp only [φ₁, φ₂, φ₃]; ring
  have hsplit : (∫ z in openAnnulusZero 1 r,
      (φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖ + φ₂ ‖h z‖ * complexJacobian h z) - φ₃ ‖z‖) =
      ((∫ z in openAnnulusZero 1 r, φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖) +
        (∫ z in openAnnulusZero 1 r, φ₂ ‖h z‖ * complexJacobian h z)) -
        (∫ z in openAnnulusZero 1 r, φ₃ ‖z‖) := by
    have h12 : (∫ z in openAnnulusZero 1 r,
        φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖ + φ₂ ‖h z‖ * complexJacobian h z) =
        (∫ z in openAnnulusZero 1 r, φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖) +
        (∫ z in openAnnulusZero 1 r, φ₂ ‖h z‖ * complexJacobian h z) :=
      integral_add (f := fun z ↦ φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖)
        (g := fun z ↦ φ₂ ‖h z‖ * complexJacobian h z) hint₁ hint₂
    rw [integral_sub (f := fun z ↦ φ₁ ‖h z‖ * radialNormDeriv h z / ‖z‖ +
      φ₂ ‖h z‖ * complexJacobian h z) (g := fun z ↦ φ₃ ‖z‖) (hint₁.add hint₂) hint₃, h12]
  have hφ₃_int : (∫ z in openAnnulusZero 1 r, φ₃ ‖z‖) =
      2 * Real.pi * ∫ t in (1 : ℝ)..r, t * φ₃ t :=
    setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
        (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
  rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew, hsplit,
    setIntegral_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one hr.le zero_lt_one hR.le
      hh.continuousOn hh.differentiableOn_openAnnulusZero hh.mapsTo_sphere_one hh.mapsTo_sphere
      hh.mapsTo_openAnnulusZero hφ₁_cont (integrableOn_norm_polarNormalDeriv ha hh hint),
    setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian zero_le_one hR.le
      hh.bijOn_openAnnulusZero hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg
      hφ₂_cont,
    hφ₃_int, ← mul_add,
    ← intervalIntegral.integral_add (f := φ₁) (g := fun τ ↦ τ * φ₂ τ)
      (hφ₁_cont.intervalIntegrable_of_Icc hR.le)
      ((continuousOn_id.mul hφ₂_cont).intervalIntegrable_of_Icc hR.le)]
  have hsum_congr : ∫ τ in (1 : ℝ)..R, (φ₁ τ + τ * φ₂ τ) =
      ∫ τ in (1 : ℝ)..R, 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + α) * τ ^ (-lam) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := zero_lt_one.trans_le (uIcc_of_le hR.le ▸ hτ).1
    have hrad_pos : 0 < b ^ 2 * τ ^ (2 - 2 * lam) + α :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb) (Real.rpow_pos_of_pos hτ_pos _)) hα_nn
    set S := √(b ^ 2 * τ ^ (2 - 2 * lam) + α)
    have hS_sq : S ^ 2 = b ^ 2 * τ ^ (2 - 2 * lam) + α := Real.sq_sqrt hrad_pos.le
    have hpow : τ * τ ^ (1 - 3 * lam) = τ ^ (2 - 2 * lam) * τ ^ (-lam) := by
      calc τ * τ ^ (1 - 3 * lam) = τ ^ (1 : ℝ) * τ ^ (1 - 3 * lam) := by rw [Real.rpow_one]
        _ = τ ^ ((2 - 2 * lam) + (-lam)) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
        _ = τ ^ (2 - 2 * lam) * τ ^ (-lam) := Real.rpow_add hτ_pos _ _
    dsimp only [φ₁, φ₂]
    calc (2 * a * α / S) * τ ^ (-lam) + τ * (2 * a * b ^ 2 * (τ ^ (1 - 3 * lam) / S))
        = (2 * a * α / S) * τ ^ (-lam) + 2 * a * b ^ 2 * (τ * τ ^ (1 - 3 * lam)) / S := by ring
      _ = 2 * a * ((b ^ 2 * τ ^ (2 - 2 * lam) + α) / S) * τ ^ (-lam) := by rw [hpow]; ring
      _ = 2 * a * S * τ ^ (-lam) := by
          rw [← hS_sq, sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hrad_pos).ne']
  have hlog_int : ∫ t in (1 : ℝ)..r, t * φ₃ t = α * Real.log r := by
    have hc : ∫ t in (1 : ℝ)..r, t * φ₃ t = ∫ t in (1 : ℝ)..r, α * t⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht_ne : t ≠ 0 := (zero_lt_one.trans_le (uIcc_of_le hr.le ▸ ht).1).ne'
        dsimp only [φ₃]; field_simp [ht_ne]
    rw [hc, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
      (zero_lt_one.trans hr), div_one]
  rw [hsum_congr, hlog_int, ← mul_assoc]
  exact two_pi_mul_integral_sqrt_sub_log_eq_radialExtremal ha hb hlam hr hR hN

/-- Exact pointwise residual identity for Case 2 (`alpha ≤ 0`) at `z ≠ 0` when `0 < a`, `0 < b`,
`h z ≠ 0`, and `0 ≤ b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha`. -/
theorem weightedCombinedEnergyDensity_sub_case2_eq {a b lam alpha : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) (hhz : h z ≠ 0)
    (hrad : 0 ≤ b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) :
    weightedCombinedEnergyDensity a b lam h z -
        (-2 * alpha * (angularPhaseDeriv h z / ‖z‖) +
          2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (lam + 1)) *
            complexJacobian h z +
          alpha / ‖z‖ ^ 2) =
      ((a * ‖polarNormalDeriv h z‖ -
            (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (1 - lam)) *
              ‖polarTangentialDeriv h z‖) ^ 2 +
        (-alpha * ‖h z‖ ^ (2 * lam - 2)) *
          ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
            (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2) +
        (2 * a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (1 - lam)) *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)) /
        ‖h z‖ ^ (2 * lam) := by
  have hρ_pos : 0 < ‖h z‖ := norm_pos_iff.mpr hhz
  have ht_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  set S := √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha)
  have hS_sq : S ^ 2 = b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha := Real.sq_sqrt hrad
  set p := a / b
  set q := S / (a * ‖h z‖ ^ (1 - lam))
  set B := ‖h z‖ / ‖z‖
  have hgen := weightedCombinedEnergyDensity_sub_general_eq a b lam p q 0 B h z
  have hp0 : a ^ 2 - b ^ 2 * p ^ 2 = 0 := by dsimp only [p]; field_simp [hb.ne']; ring
  have hbp : b * p = a := by dsimp only [p]; exact mul_div_cancel₀ a hb.ne'
  have hρ_1m_ne : ‖h z‖ ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
  have hρ_inv_2m : 1 / ‖h z‖ ^ (2 - 2 * lam) = ‖h z‖ ^ (2 * lam - 2) := by
    rw [one_div, ← Real.rpow_neg hρ_pos.le]; congr 1; ring
  have hq_diff : b ^ 2 - a ^ 2 * q ^ 2 = -alpha * ‖h z‖ ^ (2 * lam - 2) := by
    have hρ_sq : (‖h z‖ ^ (1 - lam)) ^ 2 = ‖h z‖ ^ (2 - 2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
    dsimp only [q]; rw [div_pow, mul_pow, hρ_sq, hS_sq]
    have hρ_2m_ne : ‖h z‖ ^ (2 - 2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have h1 : a ^ 2 * ((b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / (a ^ 2 * ‖h z‖ ^ (2 - 2 * lam))) =
        b ^ 2 + alpha * (1 / ‖h z‖ ^ (2 - 2 * lam)) := by field_simp [ha.ne', hρ_2m_ne]
    rw [h1, hρ_inv_2m]; ring
  have hρ_mul_sq : ‖h z‖ ^ (2 * lam - 2) * ‖h z‖ ^ 2 = ‖h z‖ ^ (2 * lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ_pos]; congr 1; ring
  have hρ_div_lam1 : 1 / (‖h z‖ ^ (1 - lam) * ‖h z‖ ^ (2 * lam)) = 1 / ‖h z‖ ^ (lam + 1) := by
    rw [← Real.rpow_add hρ_pos]; congr 2; ring
  have hρ_2lam_ne : ‖h z‖ ^ (2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
  have hlhs_eq :
      (2 * (a ^ 2 - b ^ 2 * p ^ 2) * 0 * radialNormDeriv h z - (a ^ 2 - b ^ 2 * p ^ 2) * 0 ^ 2 +
        2 * (b ^ 2 - a ^ 2 * q ^ 2) * B * ‖h z‖ * angularPhaseDeriv h z -
        (b ^ 2 - a ^ 2 * q ^ 2) * B ^ 2 + 2 * a * b * p * q * complexJacobian h z) /
        ‖h z‖ ^ (2 * lam) =
      -2 * alpha * (angularPhaseDeriv h z / ‖z‖) +
        2 * a * (S / ‖h z‖ ^ (lam + 1)) * complexJacobian h z + alpha / ‖z‖ ^ 2 := by
    rw [hp0, hq_diff]
    dsimp only [B, p, q]
    have ht1 : 2 * (-alpha * ‖h z‖ ^ (2 * lam - 2)) * (‖h z‖ / ‖z‖) * ‖h z‖ *
        angularPhaseDeriv h z =
        -2 * alpha * (angularPhaseDeriv h z / ‖z‖) * (‖h z‖ ^ (2 * lam - 2) * ‖h z‖ ^ 2) := by ring
    have ht2 : (-alpha * ‖h z‖ ^ (2 * lam - 2)) * (‖h z‖ / ‖z‖) ^ 2 =
        -(alpha / ‖z‖ ^ 2) * (‖h z‖ ^ (2 * lam - 2) * ‖h z‖ ^ 2) := by ring
    have ht3 : 2 * a * b * (a / b) * (S / (a * ‖h z‖ ^ (1 - lam))) * complexJacobian h z /
        ‖h z‖ ^ (2 * lam) =
        2 * a * S * complexJacobian h z * (1 / (‖h z‖ ^ (1 - lam) * ‖h z‖ ^ (2 * lam))) := by
      field_simp [ha.ne', hb.ne', hρ_1m_ne, hρ_2lam_ne]
    rw [ht1, ht2, hρ_mul_sq]
    simp only [mul_zero, zero_mul, sub_zero, zero_add]
    rw [add_div, sub_div, mul_div_cancel_right₀ _ hρ_2lam_ne, mul_div_cancel_right₀ _ hρ_2lam_ne,
      ht3, hρ_div_lam1]; ring
  rw [hlhs_eq, hp0, hq_diff, hbp] at hgen
  rw [hgen]; congr 1; dsimp only [p, q]; field_simp [ha.ne', hb.ne', hρ_1m_ne]; ring

/-- Case 2 (`alpha ≤ 0`) pointwise lower bound on `weightedCombinedEnergyDensity` at `z ≠ 0` when
`0 < a`, `0 < b`, `h z ≠ 0`, and `0 ≤ b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha`. -/
theorem weightedCombinedEnergyDensity_ge_case2 {a b lam alpha : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hα : alpha ≤ 0) (hz : z ≠ 0) (hhz : h z ≠ 0)
    (hrad : 0 ≤ b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) :
    -2 * alpha * (angularPhaseDeriv h z / ‖z‖) +
      2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (lam + 1)) *
        complexJacobian h z +
      alpha / ‖z‖ ^ 2 ≤
      weightedCombinedEnergyDensity a b lam h z := by
  rw [← sub_nonneg, weightedCombinedEnergyDensity_sub_case2_eq ha hb hz hhz hrad]
  have hρ_pos : 0 < ‖h z‖ := norm_pos_iff.mpr hhz
  have h1 : 0 ≤ (-alpha * ‖h z‖ ^ (2 * lam - 2)) *
      ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
        (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hα) (Real.rpow_nonneg hρ_pos.le _))
      (add_nonneg (sub_nonneg.mpr (norm_mul_angularPhaseDeriv_sq_le_norm_sq h z)) (sq_nonneg _))
  have h2 : 0 ≤ (2 * a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (1 - lam)) *
      (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hρ_pos.le _)) (sub_nonneg.mpr (complexJacobian_le_mul h hz))
  refine div_nonneg ?_ (Real.rpow_nonneg hρ_pos.le _)
  linarith [sq_nonneg (a * ‖polarNormalDeriv h z‖ -
    (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + alpha) / ‖h z‖ ^ (1 - lam)) * ‖polarTangentialDeriv h z‖)]

private lemma integrableOn_case2_lowerBound {a b lam r R alpha : ℝ} {h : ℂ → ℂ} (hb : 0 < b)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    let φ₂ : ℝ → ℝ := fun τ ↦ 2 * a * (√(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) / τ ^ (lam + 1))
    let φ₃ : ℝ → ℝ := fun t ↦ alpha / t ^ 2
    ContinuousOn φ₂ (Icc 1 R) ∧
      IntegrableOn (fun z : ℂ ↦ -2 * alpha * (angularPhaseDeriv h z / ‖z‖))
        (openAnnulusZero 1 r) volume ∧
      IntegrableOn (fun z : ℂ ↦ φ₂ ‖h z‖ * complexJacobian h z) (openAnnulusZero 1 r) volume ∧
      IntegrableOn (fun z : ℂ ↦ φ₃ ‖z‖) (openAnnulusZero 1 r) volume := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hφ₂_cont : ContinuousOn
      (fun τ ↦ 2 * a * (√(b ^ 2 * τ ^ (2 - 2 * lam) + alpha) / τ ^ (lam + 1))) (Icc 1 R) :=
    continuousOn_const.mul ((((continuousOn_const.mul (continuousOn_id.rpow_const fun τ
      (hτ : τ ∈ Icc 1 R) ↦ Or.inl (zero_lt_one.trans_le hτ.1).ne')).add
      continuousOn_const).sqrt).div (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
        Or.inl (zero_lt_one.trans_le hτ.1).ne')
      fun τ hτ ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hτ.1) _).ne')
  have hφ₃_cont : ContinuousOn (fun t : ℝ ↦ alpha / t ^ 2) (Icc 1 r) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
      (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne'
  have hint_phase := integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm zero_lt_one zero_lt_one
    (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r))
    (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R))
    (integrableOn_norm_polarTangentialDeriv hb hh hint)
  exact ⟨hφ₂_cont, hint_phase.const_mul (-2 * alpha),
    ((integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff hh.bijOn_openAnnulusZero
      hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg).mpr
      (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hR.le hφ₂_cont)).congr_fun
      (fun _ _ ↦ mul_comm _ _) (measurableSet_openAnnulusZero 1 r),
    integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le hφ₃_cont⟩

/-- Exact annular integral evaluation of the Case 2 lower density over `openAnnulusZero 1 r`,
yielding `weightedCombinedEnergy` of `radialExtremal`. -/
theorem setIntegral_case2_lowerBound_eq {a b lam r R : ℝ} {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    ∫ z in openAnnulusZero 1 r,
        (-2 * nitscheAlphaParam a b lam r R * (angularPhaseDeriv h z / ‖z‖) +
          2 * a *
            (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R) /
              ‖h z‖ ^ (lam + 1)) * complexJacobian h z +
          nitscheAlphaParam a b lam r R / ‖z‖ ^ 2) =
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  set φ₂ : ℝ → ℝ := fun τ ↦ 2 * a * (√(b ^ 2 * τ ^ (2 - 2 * lam) + α) / τ ^ (lam + 1))
  set φ₃ : ℝ → ℝ := fun t ↦ α / t ^ 2
  obtain ⟨hφ₂_cont, hint₁, hint₂, hint₃⟩ :=
    integrableOn_case2_lowerBound (a := a) (lam := lam) (alpha := α) hb hh hint
  have hrew : EqOn
      (fun z : ℂ ↦ -2 * α * (angularPhaseDeriv h z / ‖z‖) +
        2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (lam + 1)) *
          complexJacobian h z + α / ‖z‖ ^ 2)
      (fun z : ℂ ↦ (-2 * α * (angularPhaseDeriv h z / ‖z‖) + φ₂ ‖h z‖ * complexJacobian h z) +
        φ₃ ‖z‖) (openAnnulusZero 1 r) := fun _ _ ↦ rfl
  have hsplit : (∫ z in openAnnulusZero 1 r,
      (-2 * α * (angularPhaseDeriv h z / ‖z‖) + φ₂ ‖h z‖ * complexJacobian h z) + φ₃ ‖z‖) =
      ((∫ z in openAnnulusZero 1 r, -2 * α * (angularPhaseDeriv h z / ‖z‖)) +
        (∫ z in openAnnulusZero 1 r, φ₂ ‖h z‖ * complexJacobian h z)) +
        (∫ z in openAnnulusZero 1 r, φ₃ ‖z‖) := by
    have h12 : (∫ z in openAnnulusZero 1 r,
        -2 * α * (angularPhaseDeriv h z / ‖z‖) + φ₂ ‖h z‖ * complexJacobian h z) =
        (∫ z in openAnnulusZero 1 r, -2 * α * (angularPhaseDeriv h z / ‖z‖)) +
        (∫ z in openAnnulusZero 1 r, φ₂ ‖h z‖ * complexJacobian h z) :=
      integral_add (f := fun z ↦ -2 * α * (angularPhaseDeriv h z / ‖z‖))
        (g := fun z ↦ φ₂ ‖h z‖ * complexJacobian h z) hint₁ hint₂
    rw [integral_add (f := fun z ↦ -2 * α * (angularPhaseDeriv h z / ‖z‖) +
      φ₂ ‖h z‖ * complexJacobian h z) (g := fun z ↦ φ₃ ‖z‖) (hint₁.add hint₂) hint₃, h12]
  have hφ₃_int : (∫ z in openAnnulusZero 1 r, φ₃ ‖z‖) =
      2 * Real.pi * ∫ t in (1 : ℝ)..r, t * φ₃ t :=
    setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
        (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
  rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew, hsplit,
    MeasureTheory.integral_const_mul,
    setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm hr zero_lt_one hR hh.continuousOn
      hh.bijOn_closedAnnulusZero hh.mapsTo_sphere_one hh.mapsTo_sphere
      hh.contDiffOn_openAnnulusZero hh.complexJacobian_nonneg
      (integrableOn_norm_polarTangentialDeriv hb hh hint),
    setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian zero_le_one hR.le
      hh.bijOn_openAnnulusZero hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg
      hφ₂_cont,
    hφ₃_int]
  have hτ_congr : ∫ τ in (1 : ℝ)..R, τ * φ₂ τ =
      ∫ τ in (1 : ℝ)..R, 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + α) * τ ^ (-lam) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ_pos : 0 < τ := zero_lt_one.trans_le (uIcc_of_le hR.le ▸ hτ).1
      have hdiv : τ / τ ^ (lam + 1) = τ ^ (-lam) := by
        calc τ / τ ^ (lam + 1) = τ ^ (1 : ℝ) / τ ^ (lam + 1) := by rw [Real.rpow_one]
          _ = τ ^ (-lam) := by rw [← Real.rpow_sub hτ_pos]; congr 1; ring
      dsimp only [φ₂]; rw [← hdiv]; ring
  have hlog_int : ∫ t in (1 : ℝ)..r, t * φ₃ t = α * Real.log r := by
    have hc : ∫ t in (1 : ℝ)..r, t * φ₃ t = ∫ t in (1 : ℝ)..r, α * t⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht_ne : t ≠ 0 := (zero_lt_one.trans_le (uIcc_of_le hr.le ▸ ht).1).ne'
        dsimp only [φ₃]; field_simp [ht_ne]
    rw [hc, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
      (zero_lt_one.trans hr), div_one]
  rw [hτ_congr, hlog_int]
  rw [show -2 * α * (2 * Real.pi * Real.log r) +
      2 * Real.pi * (∫ τ in (1 : ℝ)..R, 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + α) * τ ^ (-lam)) +
      2 * Real.pi * (α * Real.log r) =
      2 * Real.pi * (∫ τ in (1 : ℝ)..R, 2 * a * √(b ^ 2 * τ ^ (2 - 2 * lam) + α) * τ ^ (-lam)) -
        2 * Real.pi * α * Real.log r by ring]
  exact two_pi_mul_integral_sqrt_sub_log_eq_radialExtremal ha hb hlam hr hR hN

/-- Global minimization of the real Bochner weighted combined energy `𝔼_λ[h]` over admissible
annulus homeomorphisms when `λ ≠ 1` and `SatisfiesNitsche a b lam r R` holds:
`weightedCombinedEnergy a b lam r (radialExtremal ...) ≤ weightedCombinedEnergy a b lam r h`. -/
theorem weightedCombinedEnergy_ge_radialExtremal {a b lam r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) ≤
      weightedCombinedEnergy a b lam r h := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  rcases le_total 0 α with hα_nn | hα_le
  · rw [← setIntegral_case1_lowerBound_eq ha hb hlam hN hα_nn hh hint, weightedCombinedEnergy_def]
    obtain ⟨_, _, hi1, hi2, hi3⟩ := integrableOn_case1_lowerBound (lam := lam) ha hb hα_nn hh hint
    have hL₁_int : IntegrableOn
        (fun z : ℂ ↦
          (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) * (radialNormDeriv h z / ‖z‖) *
            ‖h z‖ ^ (-lam) +
          2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            complexJacobian h z - α / ‖z‖ ^ 2)
        (openAnnulusZero 1 r) :=
      ((hi1.add hi2).sub hi3).congr_fun (fun z _ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]; ring) (measurableSet_openAnnulusZero 1 r)
    exact setIntegral_mono_on hL₁_int hint (measurableSet_openAnnulusZero 1 r) fun z hz ↦
      weightedCombinedEnergyDensity_ge_case1 ha hb hα_nn
        (norm_pos_iff.mp (zero_lt_one.trans hz.1)) (hh.ne_zero_of_mem_openAnnulusZero hz)
  · rw [← setIntegral_case2_lowerBound_eq ha hb hlam hN hh hint, weightedCombinedEnergy_def]
    obtain ⟨_, hi1, hi2, hi3⟩ :=
      integrableOn_case2_lowerBound (a := a) (lam := lam) (alpha := α) hb hh hint
    refine setIntegral_mono_on ((hi1.add hi2).add hi3) hint (measurableSet_openAnnulusZero 1 r)
      fun z hz ↦ ?_
    have hhz_op : h z ∈ openAnnulusZero 1 R := hh.mapsTo_openAnnulusZero hz
    exact weightedCombinedEnergyDensity_ge_case2 ha hb hα_le
      (norm_pos_iff.mp (zero_lt_one.trans hz.1)) (hh.ne_zero_of_mem_openAnnulusZero hz)
      (target_radicand_nonneg_of_mem_Icc hb hR.le (nitscheAlphaParam_ge ha hb hlam hr hR hN)
        ⟨hhz_op.1.le, hhz_op.2.le⟩)

/-- Unconditional `ℝ≥0∞` global minimization of `weightedCombinedEnergyENNReal` over all admissible
annulus homeomorphisms `IsAnnulusHomeo r R h` when `λ ≠ 1` and `SatisfiesNitsche a b lam r R`. -/
theorem weightedCombinedEnergyENNReal_ge_radialExtremal {a b lam r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hh : IsAnnulusHomeo r R h) :
    weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) ≤
      weightedCombinedEnergyENNReal a b lam r h := by
  rcases eq_top_or_lt_top (weightedCombinedEnergyENNReal a b lam r h) with htop | hlt
  · exact htop ▸ le_top
  · have hint := (integrableOn_weightedCombinedEnergyDensity_iff_lt_top hh a b lam).mpr hlt
    rw [← ofReal_weightedCombinedEnergy_eq
        (integrableOn_weightedCombinedEnergyDensity_radialExtremal ha hb hlam hh.one_lt_left
          hh.one_lt_right hN),
      ← ofReal_weightedCombinedEnergy_eq hint]
    exact ENNReal.ofReal_le_ofReal (weightedCombinedEnergy_ge_radialExtremal ha hb hlam hN hh hint)

/-- Attainment of the minimum of `weightedCombinedEnergy a b lam r` (`λ ≠ 1`) at
`radialExtremal a b lam r R` across all finite-energy maps in `IsAnnulusHomeo r R`. -/
theorem isLeast_weightedCombinedEnergy_radialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    IsLeast
      (weightedCombinedEnergy a b lam r ''
        {h : ℂ → ℂ | IsAnnulusHomeo r R h ∧
          IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume})
      (weightedCombinedEnergy a b lam r (radialExtremal a b lam r R)) :=
  ⟨⟨radialExtremal a b lam r R,
      ⟨isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN,
        integrableOn_weightedCombinedEnergyDensity_radialExtremal ha hb hlam hr hR hN⟩,
      rfl⟩,
    fun _ ⟨_, ⟨hh, hint⟩, heq⟩ ↦
      heq ▸ weightedCombinedEnergy_ge_radialExtremal ha hb hlam hN hh hint⟩

/-- Attainment of the unconditional `ℝ≥0∞` minimum of `weightedCombinedEnergyENNReal a b lam r`
(`λ ≠ 1`) at `radialExtremal a b lam r R` across all maps in `IsAnnulusHomeo r R`. -/
theorem isLeast_weightedCombinedEnergyENNReal_radialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    IsLeast
      (weightedCombinedEnergyENNReal a b lam r '' {h : ℂ → ℂ | IsAnnulusHomeo r R h})
      (weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R)) :=
  ⟨⟨radialExtremal a b lam r R, isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN, rfl⟩,
    fun _ ⟨_, hh, heq⟩ ↦ heq ▸ weightedCombinedEnergyENNReal_ge_radialExtremal ha hb hlam hN hh⟩

end NonCriticalCase

/-! ### 4. Critical exponent `λ = 1`: `L²` polar bounds and minimization -/

section CriticalCase

/-- Evaluation of `weightedCombinedEnergyDensity` at the critical exponent `lam = 1`. -/
@[grind =] theorem weightedCombinedEnergyDensity_one_apply (a b : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b 1 h z =
      (a ^ 2 * ‖polarNormalDeriv h z‖ ^ 2 + b ^ 2 * ‖polarTangentialDeriv h z‖ ^ 2) /
        ‖h z‖ ^ 2 := by
  rw [weightedCombinedEnergyDensity_apply, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
    Real.rpow_natCast]

/-- Unconditional quadratic lower bound on `weightedCombinedEnergyDensity a b 1 h z` for arbitrary
real parameters `p, q`. -/
theorem weightedCombinedEnergyDensity_one_ge_general (a b p q : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    ((a ^ 2 - b ^ 2 * p ^ 2) * ‖polarNormalDeriv h z‖ ^ 2 +
        (b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
        2 * p * q * a * b * ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖) / ‖h z‖ ^ 2 ≤
      weightedCombinedEnergyDensity a b 1 h z := by
  have h := weightedCombinedEnergyDensity_ge_quad a b 1 p q h z
  rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at h
  refine le_trans (le_of_eq ?_) h; congr 1; ring

/-- Exact pointwise residual identity for Case 1 (`q = b / a`) at `lam = 1`. -/
theorem weightedCombinedEnergyDensity_one_sub_case1_eq (a b p : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b 1 h z -
        ((a ^ 2 - b ^ 2 * p ^ 2) * radialNormDeriv h z ^ 2 +
          2 * p * b ^ 2 * complexJacobian h z) / ‖h z‖ ^ 2 =
      ((b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
        (a ^ 2 - b ^ 2 * p ^ 2) * (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
        2 * p * b ^ 2 *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)) /
        ‖h z‖ ^ 2 := by
  rw [weightedCombinedEnergyDensity_one_apply, ← sub_div]; congr 1; ring

/-- Case 1 pointwise lower bound on `weightedCombinedEnergyDensity a b 1 h z` at `z ≠ 0` when
`0 ≤ p` and `0 ≤ a ^ 2 - b ^ 2 * p ^ 2`. -/
theorem weightedCombinedEnergyDensity_one_ge_case1 {a b p : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hp0 : 0 ≤ p) (hp : 0 ≤ a ^ 2 - b ^ 2 * p ^ 2) :
    ((a ^ 2 - b ^ 2 * p ^ 2) * radialNormDeriv h z ^ 2 + 2 * p * b ^ 2 * complexJacobian h z) /
        ‖h z‖ ^ 2 ≤
      weightedCombinedEnergyDensity a b 1 h z := by
  rw [← sub_nonneg, weightedCombinedEnergyDensity_one_sub_case1_eq]
  have h1 : 0 ≤ (a ^ 2 - b ^ 2 * p ^ 2) * (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) :=
    mul_nonneg hp (sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq h z))
  have h2 : 0 ≤ 2 * p * b ^ 2 *
      (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (complexJacobian_le_mul h hz))
  refine div_nonneg ?_ (sq_nonneg _)
  linarith [sq_nonneg (b * p * ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖)]

/-- Exact pointwise residual identity for Case 2 (`p = a / b`) at `lam = 1`. -/
theorem weightedCombinedEnergyDensity_one_sub_case2_eq (a b q : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b 1 h z -
        ((b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
          2 * a ^ 2 * q * complexJacobian h z) / ‖h z‖ ^ 2 =
      ((a * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖) ^ 2 +
        2 * a ^ 2 * q *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)) /
        ‖h z‖ ^ 2 := by
  rw [weightedCombinedEnergyDensity_one_apply, ← sub_div]; congr 1; ring

/-- Case 2 pointwise lower bound on `weightedCombinedEnergyDensity a b 1 h z` at `z ≠ 0` when
`0 ≤ q`. -/
theorem weightedCombinedEnergyDensity_one_ge_case2 (a b : ℝ) {q : ℝ} {h : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hq0 : 0 ≤ q) :
    ((b ^ 2 - a ^ 2 * q ^ 2) * ‖polarTangentialDeriv h z‖ ^ 2 +
        2 * a ^ 2 * q * complexJacobian h z) / ‖h z‖ ^ 2 ≤
      weightedCombinedEnergyDensity a b 1 h z := by
  rw [← sub_nonneg, weightedCombinedEnergyDensity_one_sub_case2_eq]
  have h1 : 0 ≤ 2 * a ^ 2 * q *
      (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (complexJacobian_le_mul h hz))
  refine div_nonneg ?_ (sq_nonneg _)
  linarith [sq_nonneg (a * ‖polarNormalDeriv h z‖ - a * q * ‖polarTangentialDeriv h z‖)]

/-- Exact annular integral `∫ z in openAnnulusZero 1 r, 1 / ‖z‖ ^ 2 = 2 * π * log r` for `1 ≤ r`.
-/
theorem setIntegral_openAnnulusZero_inv_norm_sq {r : ℝ} (hr : 1 ≤ r) :
    ∫ z in openAnnulusZero 1 r, (1 : ℝ) / ‖z‖ ^ 2 = 2 * Real.pi * Real.log r := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) (Icc 1 r) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
      (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne'
  rw [setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one hr hcont]
  have hcongr : ∫ t in (1 : ℝ)..r, t * ((1 : ℝ) / t ^ 2) = ∫ t in (1 : ℝ)..r, t⁻¹ :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have ht_ne : t ≠ 0 := (zero_lt_one.trans_le (uIcc_of_le hr ▸ ht).1).ne'
      field_simp [ht_ne]
  rw [hcongr, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hr), div_one]

/-- Annular logarithmic radial-modulus integral identity:
`∫ z in openAnnulusZero 1 r, radialNormDeriv h z / (‖z‖ * ‖h z‖) = 2 * π * log R` for any
`IsAnnulusHomeo r R h` with `IntegrableOn (‖polarNormalDeriv h ·‖) (openAnnulusZero 1 r)`. -/
theorem setIntegral_radialNormDeriv_div_norm_mul_norm {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero 1 r) volume) :
    ∫ z in openAnnulusZero 1 r, radialNormDeriv h z / (‖z‖ * ‖h z‖) =
      2 * Real.pi * Real.log R := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hφ : ContinuousOn (fun τ : ℝ ↦ τ⁻¹) (Icc 1 R) :=
    ContinuousOn.inv₀ continuousOn_id fun τ hτ ↦ (zero_lt_one.trans_le hτ.1).ne'
  simp_rw [show ∀ z : ℂ, radialNormDeriv h z / (‖z‖ * ‖h z‖) =
    ‖h z‖⁻¹ * radialNormDeriv h z / ‖z‖ from fun _ ↦ by ring]
  rw [setIntegral_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one hr.le zero_lt_one hR.le
    hh.continuousOn hh.differentiableOn_openAnnulusZero hh.mapsTo_sphere_one hh.mapsTo_sphere
    hh.mapsTo_openAnnulusZero hφ hN,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR), div_one]

private lemma integrableOn_radialNormDeriv_sq_div_norm_sq {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hN2 : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2)
      (openAnnulusZero 1 r) volume := by
  have hh_meas : AEMeasurable h (volume.restrict (openAnnulusZero 1 r)) :=
    ((hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).aestronglyMeasurable
      (measurableSet_openAnnulusZero 1 r)).aemeasurable
  have hrad_meas : AEMeasurable (radialNormDeriv h) (volume.restrict (openAnnulusZero 1 r)) := by
    rw [radialNormDeriv_def]
    exact Complex.measurable_re.comp_aemeasurable
      (((continuous_star.measurable.comp_aemeasurable hh_meas).div
        (Complex.measurable_ofReal.comp_aemeasurable hh_meas.norm)).mul
        (measurable_polarNormalDeriv h).aemeasurable)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2)
      (volume.restrict (openAnnulusZero 1 r)) :=
    ((hrad_meas.pow_const 2).div (hh_meas.norm.pow_const 2)).aestronglyMeasurable
  refine hN2.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
  have hhz_ge : 1 ≤ ‖h z‖ := (hh.mapsTo_openAnnulusZero hz).1.le
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (div_le_self (sq_nonneg _) (one_le_pow₀ hhz_ge)).trans (radialNormDeriv_sq_le_norm_sq h z)

private lemma sq_setIntegral_div_norm_mul_norm_le_aux {r : ℝ} {f g : ℂ → ℝ} (hr : 1 < r)
    (hf2 : IntegrableOn (fun z : ℂ ↦ f z ^ 2 / g z ^ 2) (openAnnulusZero 1 r) volume)
    (hfg : IntegrableOn (fun z : ℂ ↦ f z / (‖z‖ * g z)) (openAnnulusZero 1 r) volume) :
    (∫ z in openAnnulusZero 1 r, f z / (‖z‖ * g z)) ^ 2 ≤
      (∫ z in openAnnulusZero 1 r, f z ^ 2 / g z ^ 2) * (2 * Real.pi * Real.log r) := by
  set I₁ := ∫ z in openAnnulusZero 1 r, f z / (‖z‖ * g z)
  set I₂ := ∫ z in openAnnulusZero 1 r, f z ^ 2 / g z ^ 2
  set L := 2 * Real.pi * Real.log r
  have hL : 0 < L := mul_pos Real.two_pi_pos (Real.log_pos hr)
  set c : ℝ := I₁ / L
  have h2 := hfg.const_mul (2 * c)
  have h3 := (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
    (φ := fun t : ℝ ↦ (1 : ℝ) / t ^ 2) (continuousOn_const.div (continuousOn_id.pow 2)
      fun t ht ↦ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')).const_mul (c ^ 2)
  have hcongr : EqOn (fun z : ℂ ↦ (f z / g z - c / ‖z‖) ^ 2)
      (fun z : ℂ ↦ (f z ^ 2 / g z ^ 2 - 2 * c * (f z / (‖z‖ * g z))) +
        c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) (openAnnulusZero 1 r) := fun z _ ↦ by ring
  have hnn : 0 ≤ I₂ - 2 * c * I₁ + c ^ 2 * L := by
    have hL_eq : L = ∫ z in openAnnulusZero 1 r, (1 : ℝ) / ‖z‖ ^ 2 :=
      (setIntegral_openAnnulusZero_inv_norm_sq hr.le).symm
    have hsplit : (∫ z in openAnnulusZero 1 r,
        (f z ^ 2 / g z ^ 2 - 2 * c * (f z / (‖z‖ * g z))) + c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) =
        I₂ - 2 * c * I₁ + c ^ 2 * L := by
      have hi1 : (∫ z in openAnnulusZero 1 r,
          f z ^ 2 / g z ^ 2 - 2 * c * (f z / (‖z‖ * g z))) = I₂ - 2 * c * I₁ := by
        rw [integral_sub (f := fun z ↦ f z ^ 2 / g z ^ 2)
          (g := fun z ↦ 2 * c * (f z / (‖z‖ * g z))) hf2 h2, MeasureTheory.integral_const_mul]
      have hi2 : (∫ z in openAnnulusZero 1 r, c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) = c ^ 2 * L := by
        rw [MeasureTheory.integral_const_mul, hL_eq]
      have hsub : IntegrableOn (fun z : ℂ ↦ f z ^ 2 / g z ^ 2 - 2 * c * (f z / (‖z‖ * g z)))
          (openAnnulusZero 1 r) volume := hf2.sub h2
      rw [MeasureTheory.integral_add
        (f := fun z ↦ f z ^ 2 / g z ^ 2 - 2 * c * (f z / (‖z‖ * g z)))
        (g := fun z ↦ c ^ 2 * ((1 : ℝ) / ‖z‖ ^ 2)) hsub h3, hi1, hi2]
    rw [← hsplit, ← setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hcongr]
    exact setIntegral_nonneg (measurableSet_openAnnulusZero 1 r) fun _ _ ↦ sq_nonneg _
  have hid : I₂ - 2 * (I₁ / L) * I₁ + (I₁ / L) ^ 2 * L = I₂ - I₁ ^ 2 / L := by
    field_simp [hL.ne']; ring
  dsimp only [c] at hnn; rw [hid] at hnn
  exact (div_le_iff₀ hL).mp (by linarith)

/-- Annular Cauchy–Schwarz inequality `(3.26)` for the radial modulus derivative:
`(∫ z in openAnnulusZero 1 r, radialNormDeriv h z / (‖z‖ * ‖h z‖)) ^ 2 ≤
(∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) * (2 * π * log r)`. -/
theorem sq_setIntegral_radialNormDeriv_div_norm_mul_norm_le {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hN2 : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero 1 r) volume) :
    (∫ z in openAnnulusZero 1 r, radialNormDeriv h z / (‖z‖ * ‖h z‖)) ^ 2 ≤
      (∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) *
        (2 * Real.pi * Real.log r) := by
  have hφ : ContinuousOn (fun τ : ℝ ↦ τ⁻¹) (Icc 1 R) :=
    ContinuousOn.inv₀ continuousOn_id fun τ hτ ↦ (zero_lt_one.trans_le hτ.1).ne'
  have hfg := (integrableOn_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one
    hh.differentiableOn_openAnnulusZero
    (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R)) hφ hN)
    |>.congr_fun (fun z _ ↦ by
      change ‖h z‖⁻¹ * radialNormDeriv h z / ‖z‖ = radialNormDeriv h z / (‖z‖ * ‖h z‖)
      ring) (measurableSet_openAnnulusZero 1 r)
  exact sq_setIntegral_div_norm_mul_norm_le_aux hh.one_lt_left
    (integrableOn_radialNormDeriv_sq_div_norm_sq hh hN2) hfg

/-- Annular `L²` radial-modulus lower bound `(3.28)`:
`2 * π * (log R) ^ 2 / log r ≤ ∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2`. -/
theorem setIntegral_radialNormDeriv_sq_div_norm_sq_ge {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hN2 : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero 1 r) volume) :
    2 * Real.pi * Real.log R ^ 2 / Real.log r ≤
      ∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2 := by
  have hcs := sq_setIntegral_radialNormDeriv_div_norm_mul_norm_le hh hN2 hN
  rw [setIntegral_radialNormDeriv_div_norm_mul_norm hh hN] at hcs
  have hL : 0 < 2 * Real.pi * Real.log r :=
    mul_pos Real.two_pi_pos (Real.log_pos hh.one_lt_left)
  have hlogr : Real.log r ≠ 0 := (Real.log_pos hh.one_lt_left).ne'
  calc 2 * Real.pi * Real.log R ^ 2 / Real.log r
      = (2 * Real.pi * Real.log R) ^ 2 / (2 * Real.pi * Real.log r) := by
        field_simp [Real.two_pi_pos.ne', hlogr]
    _ ≤ ∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2 :=
        (div_le_iff₀ hL).mpr hcs

/-- Integrability of `z ↦ complexJacobian h z / ‖h z‖ ^ 2` on `openAnnulusZero 1 r` for any
`IsAnnulusHomeo r R h`. -/
theorem integrableOn_complexJacobian_div_norm_sq {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    IntegrableOn (fun z : ℂ ↦ complexJacobian h z / ‖h z‖ ^ 2) (openAnnulusZero 1 r) volume := by
  have hφ : ContinuousOn (fun τ : ℝ ↦ (1 : ℝ) / τ ^ 2) (Icc 1 R) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun τ hτ ↦
      (sq_pos_of_pos (zero_lt_one.trans_le hτ.1)).ne'
  have hi := (integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff hh.bijOn_openAnnulusZero
    hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg).mpr
    (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hh.one_lt_right.le hφ)
  exact hi.congr_fun (fun z _ ↦ by
    change complexJacobian h z * ((1 : ℝ) / ‖h z‖ ^ 2) = complexJacobian h z / ‖h z‖ ^ 2; ring)
    (measurableSet_openAnnulusZero 1 r)

/-- Annular Jacobian integral `(3.29)`:
`∫ z in openAnnulusZero 1 r, complexJacobian h z / ‖h z‖ ^ 2 = 2 * π * log R` for any
`IsAnnulusHomeo r R h`. -/
theorem setIntegral_complexJacobian_div_norm_sq {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) :
    ∫ z in openAnnulusZero 1 r, complexJacobian h z / ‖h z‖ ^ 2 = 2 * Real.pi * Real.log R := by
  have hR : 1 < R := hh.one_lt_right
  have hφ : ContinuousOn (fun τ : ℝ ↦ (1 : ℝ) / τ ^ 2) (Icc 1 R) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun τ hτ ↦
      (sq_pos_of_pos (zero_lt_one.trans_le hτ.1)).ne'
  have hrew : EqOn (fun z : ℂ ↦ complexJacobian h z / ‖h z‖ ^ 2)
      (fun z : ℂ ↦ ((1 : ℝ) / ‖h z‖ ^ 2) * complexJacobian h z) (openAnnulusZero 1 r) :=
    fun _ _ ↦ by ring
  rw [setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew,
    setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian zero_le_one hR.le
      hh.bijOn_openAnnulusZero hh.differentiableOn_openAnnulusZero hh.complexJacobian_nonneg hφ]
  have hcongr : ∫ τ in (1 : ℝ)..R, τ * ((1 : ℝ) / τ ^ 2) = ∫ τ in (1 : ℝ)..R, τ⁻¹ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ_ne : τ ≠ 0 := (zero_lt_one.trans_le (uIcc_of_le hR.le ▸ hτ).1).ne'
      field_simp [hτ_ne]
  rw [hcongr, integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR), div_one]

private lemma integrableOn_norm_polarTangentialDeriv_sq_div_norm_sq {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hT2 : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2)
      (openAnnulusZero 1 r) volume := by
  have hh_meas : AEMeasurable h (volume.restrict (openAnnulusZero 1 r)) :=
    ((hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).aestronglyMeasurable
      (measurableSet_openAnnulusZero 1 r)).aemeasurable
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2)
      (volume.restrict (openAnnulusZero 1 r)) :=
    (((measurable_polarTangentialDeriv h).norm.pow_const 2).aemeasurable.div
      (hh_meas.norm.pow_const 2)).aestronglyMeasurable
  refine hT2.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (hh.mapsTo_openAnnulusZero hz).1.le)

private lemma integrableOn_norm_polarTangentialDeriv_div_norm_mul_norm {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r) volume) :
    IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))
      (openAnnulusZero 1 r) volume := by
  have hh_meas : AEMeasurable h (volume.restrict (openAnnulusZero 1 r)) :=
    ((hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).aestronglyMeasurable
      (measurableSet_openAnnulusZero 1 r)).aemeasurable
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖))
      (volume.restrict (openAnnulusZero 1 r)) :=
    ((measurable_polarTangentialDeriv h).norm.aemeasurable.div
      (measurable_norm.aemeasurable.mul hh_meas.norm)).aestronglyMeasurable
  refine hT.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero 1 r)] with z hz
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (mem_openAnnulusZero_iff.mp hz).1.le (hh.mapsTo_openAnnulusZero hz).1.le)

/-- Annular Cauchy–Schwarz inequality `(3.33)` for the tangential derivative:
`(∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖)) ^ 2 ≤
(∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) * (2 * π * log r)`. -/
theorem sq_setIntegral_norm_polarTangentialDeriv_div_norm_mul_norm_le {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hT2 : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r) volume) :
    (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖)) ^ 2 ≤
      (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) *
        (2 * Real.pi * Real.log r) :=
  sq_setIntegral_div_norm_mul_norm_le_aux hh.one_lt_left
    (integrableOn_norm_polarTangentialDeriv_sq_div_norm_sq hh hT2)
    (integrableOn_norm_polarTangentialDeriv_div_norm_mul_norm hh hT)

/-- Annular angular-phase comparison `(3.34)`:
`2 * π * log r ≤ ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖)`. -/
theorem two_pi_mul_log_le_setIntegral_norm_polarTangentialDeriv_div {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r) volume) :
    2 * Real.pi * Real.log r ≤
      ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) := by
  have hint_phase := integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm zero_lt_one zero_lt_one
    (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r))
    (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R)) hT
  have hint_rhs := integrableOn_norm_polarTangentialDeriv_div_norm_mul_norm hh hT
  rw [← setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm hh.one_lt_left zero_lt_one
    hh.one_lt_right hh.continuousOn hh.bijOn_closedAnnulusZero hh.mapsTo_sphere_one
    hh.mapsTo_sphere hh.contDiffOn_openAnnulusZero hh.complexJacobian_nonneg hT]
  refine setIntegral_mono_on hint_phase hint_rhs (measurableSet_openAnnulusZero 1 r) fun z hz ↦ ?_
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
  have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
  have hle : ‖h z‖ * angularPhaseDeriv h z ≤ ‖polarTangentialDeriv h z‖ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hhz_pos.le).trans
      (norm_mul_abs_angularPhaseDeriv_le h z)
  rw [show ‖polarTangentialDeriv h z‖ / (‖z‖ * ‖h z‖) =
      (‖polarTangentialDeriv h z‖ / ‖h z‖) / ‖z‖ by ring]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' hhz_pos).mpr hle) hz_pos.le

/-- Annular `L²` tangential lower bound `(3.35)`:
`2 * π * log r ≤ ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2`. -/
theorem setIntegral_norm_polarTangentialDeriv_sq_div_norm_sq_ge {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hT2 : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r) volume) :
    2 * Real.pi * Real.log r ≤
      ∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2 := by
  have hL : 0 < 2 * Real.pi * Real.log r :=
    mul_pos Real.two_pi_pos (Real.log_pos hh.one_lt_left)
  have hsq : (2 * Real.pi * Real.log r) ^ 2 ≤
      (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) *
        (2 * Real.pi * Real.log r) :=
    (pow_le_pow_left₀ hL.le (two_pi_mul_log_le_setIntegral_norm_polarTangentialDeriv_div hh hT)
      2).trans (sq_setIntegral_norm_polarTangentialDeriv_div_norm_mul_norm_le hh hT2 hT)
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq hL

private lemma setIntegral_one_linear_combo_le {r : ℝ} {h : ℂ → ℂ} {c₁ c₂ a b : ℝ}
    (f : ℂ → ℝ)
    (hf : IntegrableOn (fun z : ℂ ↦ f z / ‖h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hJ : IntegrableOn (fun z : ℂ ↦ complexJacobian h z / ‖h z‖ ^ 2) (openAnnulusZero 1 r) volume)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b 1 h) (openAnnulusZero 1 r) volume)
    (hpt : ∀ z ∈ openAnnulusZero 1 r,
      (c₁ * f z + c₂ * complexJacobian h z) / ‖h z‖ ^ 2 ≤
        weightedCombinedEnergyDensity a b 1 h z) :
    c₁ * (∫ z in openAnnulusZero 1 r, f z / ‖h z‖ ^ 2) +
        c₂ * (∫ z in openAnnulusZero 1 r, complexJacobian h z / ‖h z‖ ^ 2) ≤
      ∫ z in openAnnulusZero 1 r, weightedCombinedEnergyDensity a b 1 h z := by
  have h1 := hf.const_mul c₁
  have h2 := hJ.const_mul c₂
  have hrew : EqOn (fun z : ℂ ↦ (c₁ * f z + c₂ * complexJacobian h z) / ‖h z‖ ^ 2)
      (fun z : ℂ ↦ c₁ * (f z / ‖h z‖ ^ 2) + c₂ * (complexJacobian h z / ‖h z‖ ^ 2))
      (openAnnulusZero 1 r) := fun _ _ ↦ by ring
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_add h1 h2, ← setIntegral_congr_fun (measurableSet_openAnnulusZero 1 r) hrew]
  exact setIntegral_mono_on (IntegrableOn.congr_fun (h1.add h2)
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) (measurableSet_openAnnulusZero 1 r))
    hint (measurableSet_openAnnulusZero 1 r) hpt

/-- Global minimization of the real Bochner weighted combined energy `𝔼_1[h]` at the critical
exponent `λ = 1` over admissible annulus homeomorphisms:
`weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ≤ weightedCombinedEnergy a b 1 r h`. -/
theorem weightedCombinedEnergy_one_ge_logPowerExtremal {a b r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b 1 h) (openAnnulusZero 1 r) volume) :
    weightedCombinedEnergy a b 1 r (logPowerExtremal r R) ≤
      weightedCombinedEnergy a b 1 r h := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlogR : 0 < Real.log R := Real.log_pos hR
  rw [weightedCombinedEnergy_logPowerExtremal a b hr hR, weightedCombinedEnergy_def]
  have hJ_int := integrableOn_complexJacobian_div_norm_sq hh
  rcases le_total (Real.log r / Real.log R) (a / b) with hle | hge
  · set p : ℝ := Real.log r / Real.log R
    have hp0 : 0 ≤ p := (div_pos hlogr hlogR).le
    have hbp : b * p ≤ a := (le_div_iff₀' hb).mp hle
    have hp : 0 ≤ a ^ 2 - b ^ 2 * p ^ 2 := by
      have hsq : (b * p) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg hb.le hp0) hbp 2
      linarith [show (b * p) ^ 2 = b ^ 2 * p ^ 2 by ring]
    have hN2 := integrableOn_norm_polarNormalDeriv_sq ha hh hint
    have hN := integrableOn_norm_polarNormalDeriv ha hh hint
    have hmono := setIntegral_one_linear_combo_le (fun z ↦ radialNormDeriv h z ^ 2)
      (integrableOn_radialNormDeriv_sq_div_norm_sq hh hN2) hJ_int hint fun z hz ↦
      weightedCombinedEnergyDensity_one_ge_case1
        (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hp0 hp
    have hlow : 2 * Real.pi * Real.log R * (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * p) ≤
        (a ^ 2 - b ^ 2 * p ^ 2) *
            (∫ z in openAnnulusZero 1 r, radialNormDeriv h z ^ 2 / ‖h z‖ ^ 2) +
          2 * p * b ^ 2 * (∫ z in openAnnulusZero 1 r, complexJacobian h z / ‖h z‖ ^ 2) := by
      rw [setIntegral_complexJacobian_div_norm_sq hh]
      have hrad := mul_le_mul_of_nonneg_left
        (setIntegral_radialNormDeriv_sq_div_norm_sq_ge hh hN2 hN) hp
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * (Real.log R / Real.log r) + b ^ 2 * p) =
          (a ^ 2 - b ^ 2 * p ^ 2) * (2 * Real.pi * Real.log R ^ 2 / Real.log r) +
            2 * p * b ^ 2 * (2 * Real.pi * Real.log R) := by
        dsimp only [p]; field_simp [hlogr.ne', hlogR.ne']; ring
      linarith
    exact hlow.trans hmono
  · set q : ℝ := Real.log R / Real.log r
    have hq0 : 0 ≤ q := (div_pos hlogR hlogr).le
    have haq : a * q ≤ b := by
      have hinv := one_div_le_one_div_of_le (div_pos ha hb) hge
      rw [one_div_div, one_div_div] at hinv
      exact (le_div_iff₀' ha).mp hinv
    have hq : 0 ≤ b ^ 2 - a ^ 2 * q ^ 2 := by
      have hsq : (a * q) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (mul_nonneg ha.le hq0) haq 2
      linarith [show (a * q) ^ 2 = a ^ 2 * q ^ 2 by ring]
    have hT2 := integrableOn_norm_polarTangentialDeriv_sq hb hh hint
    have hT := integrableOn_norm_polarTangentialDeriv hb hh hint
    have hmono := setIntegral_one_linear_combo_le (fun z ↦ ‖polarTangentialDeriv h z‖ ^ 2)
      (integrableOn_norm_polarTangentialDeriv_sq_div_norm_sq hh hT2) hJ_int hint fun z hz ↦
      weightedCombinedEnergyDensity_one_ge_case2 a b
        (norm_pos_iff.mp (zero_lt_one.trans hz.1)) hq0
    have hlow : 2 * Real.pi * Real.log R * (a ^ 2 * q + b ^ 2 * (Real.log r / Real.log R)) ≤
        (b ^ 2 - a ^ 2 * q ^ 2) *
            (∫ z in openAnnulusZero 1 r, ‖polarTangentialDeriv h z‖ ^ 2 / ‖h z‖ ^ 2) +
          2 * a ^ 2 * q * (∫ z in openAnnulusZero 1 r, complexJacobian h z / ‖h z‖ ^ 2) := by
      rw [setIntegral_complexJacobian_div_norm_sq hh]
      have htan := mul_le_mul_of_nonneg_left
        (setIntegral_norm_polarTangentialDeriv_sq_div_norm_sq_ge hh hT2 hT) hq
      have hid : 2 * Real.pi * Real.log R * (a ^ 2 * q + b ^ 2 * (Real.log r / Real.log R)) =
          (b ^ 2 - a ^ 2 * q ^ 2) * (2 * Real.pi * Real.log r) +
            2 * a ^ 2 * q * (2 * Real.pi * Real.log R) := by
        dsimp only [q]; field_simp [hlogr.ne', hlogR.ne']; ring
      linarith
    exact hlow.trans hmono

/-- Unconditional `ℝ≥0∞` global minimization of `weightedCombinedEnergyENNReal` at the critical
exponent `λ = 1` over all admissible annulus homeomorphisms `IsAnnulusHomeo r R h`. -/
theorem weightedCombinedEnergyENNReal_one_ge_logPowerExtremal {a b r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hh : IsAnnulusHomeo r R h) :
    weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R) ≤
      weightedCombinedEnergyENNReal a b 1 r h := by
  rcases eq_top_or_lt_top (weightedCombinedEnergyENNReal a b 1 r h) with htop | hlt
  · exact htop ▸ le_top
  · have hint := (integrableOn_weightedCombinedEnergyDensity_iff_lt_top hh a b 1).mpr hlt
    rw [← ofReal_weightedCombinedEnergy_eq
        (integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b 1 hh.one_lt_left),
      ← ofReal_weightedCombinedEnergy_eq hint]
    exact ENNReal.ofReal_le_ofReal (weightedCombinedEnergy_one_ge_logPowerExtremal ha hb hh hint)

/-- Attainment of the minimum of `weightedCombinedEnergy a b 1 r` at `logPowerExtremal r R` across
all finite-energy maps in `IsAnnulusHomeo r R`. -/
theorem isLeast_weightedCombinedEnergy_one_logPowerExtremal {a b r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) :
    IsLeast
      (weightedCombinedEnergy a b 1 r ''
        {h : ℂ → ℂ | IsAnnulusHomeo r R h ∧
          IntegrableOn (weightedCombinedEnergyDensity a b 1 h) (openAnnulusZero 1 r) volume})
      (weightedCombinedEnergy a b 1 r (logPowerExtremal r R)) :=
  ⟨⟨logPowerExtremal r R,
      ⟨isAnnulusHomeo_logPowerExtremal hr hR,
        integrableOn_weightedCombinedEnergyDensity_logPowerExtremal a b 1 hr⟩,
      rfl⟩,
    fun _ ⟨_, ⟨hh, hint⟩, heq⟩ ↦
      heq ▸ weightedCombinedEnergy_one_ge_logPowerExtremal ha hb hh hint⟩

/-- Attainment of the unconditional `ℝ≥0∞` minimum of `weightedCombinedEnergyENNReal a b 1 r` at
`logPowerExtremal r R` across all maps in `IsAnnulusHomeo r R`. -/
theorem isLeast_weightedCombinedEnergyENNReal_one_logPowerExtremal {a b r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hR : 1 < R) :
    IsLeast
      (weightedCombinedEnergyENNReal a b 1 r '' {h : ℂ → ℂ | IsAnnulusHomeo r R h})
      (weightedCombinedEnergyENNReal a b 1 r (logPowerExtremal r R)) :=
  ⟨⟨logPowerExtremal r R, isAnnulusHomeo_logPowerExtremal hr hR, rfl⟩,
    fun _ ⟨_, hh, heq⟩ ↦ heq ▸ weightedCombinedEnergyENNReal_one_ge_logPowerExtremal ha hb hh⟩

end CriticalCase

end Papers.arxiv_2401_09948

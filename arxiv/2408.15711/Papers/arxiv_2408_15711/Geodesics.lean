module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sauvik Sen, "Quantum tunneling driven by
   quintessence and the role of GUP", arXiv:2408.15711 (v1), https://arxiv.org/abs/2408.15711,
   DOI: https://doi.org/10.1007/s10714-025-03440-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15711.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizon Structure and Painlevé–Gullstrand Geodesic Kinematics

Formalization of the scalar-field equation-of-state identities, Kiselev quintessence and
GUP-deformed horizon roots and ordering relations (including the counterexample and refutation
for the `w = -2/3` outer-branch horizon ordering claim), Painlevé–Gullstrand coordinate
transformation and radial null geodesics, and massive particle Painlevé–Gullstrand geodesic
kinematics (including the counterexample to the printed `√(1 - 2 f)` cross-term typo).

All results are proved inside `namespace Papers.arxiv_2408_15711` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_15711

/-! ### Scalar Field and Kiselev Specializations -/

/-- Equation-of-state ratio expressed directly in terms of kinetic and potential terms. -/
theorem eosRatio_eq_sub_add (K V : ℝ) : eosRatio K V = (K - V) / (K + V) := by
  rw [eosRatio_def, scalarPressure_def, scalarEnergyDensity_def]

/-- Scalar field potential expressed in terms of energy density, pressure, and equation of
state ratio. -/
theorem scalarPotential_eq_of_eos {K V : ℝ} (h : K + V ≠ 0) :
    (scalarEnergyDensity K V - scalarPressure K V) / 2 = V ∧
      scalarEnergyDensity K V / 2 * (1 - eosRatio K V) = V := by
  rw [scalarEnergyDensity_def, scalarPressure_def, eosRatio_eq_sub_add]
  refine ⟨by ring, ?_⟩
  field_simp [h]
  ring

/-- Scalar field kinetic term expressed in terms of energy density, pressure, and equation of
state ratio. -/
theorem scalarKinetic_eq_of_eos {K V : ℝ} (h : K + V ≠ 0) :
    (scalarEnergyDensity K V + scalarPressure K V) / 2 = K ∧
      scalarEnergyDensity K V / 2 * (1 + eosRatio K V) = K := by
  rw [scalarEnergyDensity_def, scalarPressure_def, eosRatio_eq_sub_add]
  refine ⟨by ring, ?_⟩
  field_simp [h]
  ring

/-- Specialization of the Kiselev blackening function to `w = -1 / 3`. -/
theorem kiselevF_neg_one_third {M α r : ℝ} (hr : 0 < r) :
    kiselevF M α (-1 / 3 : ℝ) r = kiselevFOneThird M α r := by
  have hexp : 3 * (-1 / 3 : ℝ) + 1 = 0 := by norm_num
  rw [kiselevF_def, kiselevFOneThird_def, hexp, Real.rpow_def_of_pos hr, mul_zero,
    Real.exp_zero, div_one]

/-- Specialization of the Kiselev blackening function to `w = -2 / 3`. -/
theorem kiselevF_neg_two_thirds {M α r : ℝ} (hr : 0 < r) :
    kiselevF M α (-2 / 3 : ℝ) r = kiselevFTwoThirds M α r := by
  have hexp : 3 * (-2 / 3 : ℝ) + 1 = -1 := by norm_num
  rw [kiselevF_def, kiselevFTwoThirds_def, hexp, Real.rpow_neg hr.le, Real.rpow_one,
    div_inv_eq_mul]

/-! ### Horizon Roots and Ordering Relations -/

/-- The initial Kiselev `w = -1 / 3` horizon radius is a root of `kiselevFOneThird`. -/
theorem kiselevFOneThird_horizonIn_eq_zero {M α : ℝ} (hM : M ≠ 0) (hα : α ≠ 1) :
    kiselevFOneThird M α (horizonInOneThird M α) = 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [kiselevFOneThird_def, horizonInOneThird_def]
  field_simp [hM, h1α]
  ring

/-- The post-emission Kiselev `w = -1 / 3` horizon radius is a root of `kiselevFOneThird`. -/
theorem kiselevFOneThird_horizonOut_eq_zero {M Ω α : ℝ} (hM : M ≠ Ω) (hα : α ≠ 1) :
    kiselevFOneThird (M - Ω) α (horizonOutOneThird M Ω α) = 0 := by
  rw [horizonOutOneThird_def]
  exact kiselevFOneThird_horizonIn_eq_zero (sub_ne_zero.mpr hM) hα

/-- The outer (`+` branch) Kiselev `w = -2 / 3` horizon radius is a root of
`kiselevFTwoThirds`. -/
theorem kiselevFTwoThirds_horizonInPlus_eq_zero {M α : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (hdisc : 0 ≤ 1 - 8 * α * M) :
    kiselevFTwoThirds M α (horizonInTwoThirdsPlus M α) = 0 := by
  set s : ℝ := Real.sqrt (1 - 8 * α * M)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1s : 1 + s ≠ 0 := by linarith
  have hsq : s ^ 2 = 1 - 8 * α * M := Real.sq_sqrt hdisc
  rw [kiselevFTwoThirds_def, horizonInTwoThirdsPlus_def]
  change 1 - 2 * M / ((1 + s) / (2 * α)) - α * ((1 + s) / (2 * α)) = 0
  field_simp [hα, h1s]
  apply mul_left_cancel₀ hM.ne'
  linear_combination -M * hsq

/-- The inner (`-` branch) Kiselev `w = -2 / 3` horizon radius is a root of
`kiselevFTwoThirds`. -/
theorem kiselevFTwoThirds_horizonInMinus_eq_zero {M α : ℝ} (hα : α ≠ 0) (hM : 0 < M)
    (hdisc : 0 ≤ 1 - 8 * α * M) :
    kiselevFTwoThirds M α (horizonInTwoThirdsMinus M α) = 0 := by
  set s : ℝ := Real.sqrt (1 - 8 * α * M)
  have hsq : s ^ 2 = 1 - 8 * α * M := Real.sq_sqrt hdisc
  have h1s : 1 - s ≠ 0 := by
    intro h
    have hs1 : s = 1 := by linarith
    have hs2 : s ^ 2 = 1 := by rw [hs1, one_pow]
    have h8 : 8 * α * M = 0 := by linarith
    have hM0 : M ≠ 0 := hM.ne'
    have : 8 * α * M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hα) hM0
    exact this h8
  rw [kiselevFTwoThirds_def, horizonInTwoThirdsMinus_def]
  change 1 - 2 * M / ((1 - s) / (2 * α)) - α * ((1 - s) / (2 * α)) = 0
  field_simp [hα, h1s]
  linear_combination -hsq

/-- The initial GUP-deformed horizon radius is a root of `gupF`. -/
theorem gupF_horizonIn_eq_zero {M β : ℝ} (hℳ : gupDeformedMass M β ≠ 0) :
    gupF M β (horizonInGUP M β) = 0 := by
  rw [gupF_def, horizonInGUP_def]
  field_simp [hℳ]
  ring

/-- The post-emission GUP-deformed horizon radius is a root of `gupF`. -/
theorem gupF_horizonOut_eq_zero {M Ω β : ℝ} (hℳ : gupDeformedMass (M - Ω) β ≠ 0) :
    gupF (M - Ω) β (horizonOutGUP M Ω β) = 0 := by
  rw [horizonOutGUP_def]
  exact gupF_horizonIn_eq_zero hℳ

/-- For Kiselev `w = -1 / 3` with `α < 1` and `Ω > 0`, the post-emission horizon is strictly
smaller than the initial horizon. -/
theorem horizonOutOneThird_lt_horizonInOneThird {M Ω α : ℝ} (hΩ : 0 < Ω) (hα : α < 1) :
    horizonOutOneThird M Ω α < horizonInOneThird M α := by
  rw [horizonOutOneThird_def, horizonInOneThird_def, horizonInOneThird_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  exact div_lt_div_of_pos_right (by linarith) h1α

/-- For the GUP-deformed Schwarzschild metric with `0 < Ω < M` and `4 β < M (M - Ω)`, the
post-emission horizon is strictly smaller than the initial horizon. -/
theorem horizonOutGUP_lt_horizonInGUP {M Ω β : ℝ} (hΩ : 0 < Ω) (hM : Ω < M)
    (hβ : 4 * β < M * (M - Ω)) : horizonOutGUP M Ω β < horizonInGUP M β := by
  have hM0 : 0 < M := lt_trans hΩ hM
  have hMΩ0 : 0 < M - Ω := sub_pos.mpr hM
  have hprod : 0 < M * (M - Ω) := mul_pos hM0 hMΩ0
  rw [horizonOutGUP_def, horizonInGUP_def, horizonInGUP_def, gupDeformedMass_def,
    gupDeformedMass_def]
  have hdiff :
      2 * (M * (1 - 2 * β / M + 4 * β / M ^ 2)) -
          2 * ((M - Ω) * (1 - 2 * β / (M - Ω) + 4 * β / (M - Ω) ^ 2)) =
        2 * Ω * (M * (M - Ω) - 4 * β) / (M * (M - Ω)) := by
    have hMn : M ≠ 0 := hM0.ne'
    have hMΩn : M - Ω ≠ 0 := hMΩ0.ne'
    field_simp [hMn, hMΩn]
    ring
  have hpos : 0 < 2 * Ω * (M * (M - Ω) - 4 * β) / (M * (M - Ω)) :=
    div_pos (mul_pos (mul_pos (by norm_num) hΩ) (sub_pos.mpr hβ)) hprod
  linarith

/-- For the inner (`-` branch) Kiselev `w = -2 / 3` black hole horizon with `α > 0`, `Ω > 0`,
and valid discriminants, the post-emission horizon is strictly smaller than the initial
horizon. -/
theorem horizonOutTwoThirdsMinus_lt_horizonInTwoThirdsMinus {M Ω α : ℝ} (hα : 0 < α)
    (hΩ : 0 < Ω) (hM : 8 * α * M ≤ 1) (hMΩ : 8 * α * (M - Ω) ≤ 1) :
    horizonOutTwoThirdsMinus M Ω α < horizonInTwoThirdsMinus M α := by
  have hdiscM : 0 ≤ 1 - 8 * α * M := sub_nonneg.mpr hM
  have hdiscMΩ : 0 ≤ 1 - 8 * α * (M - Ω) := sub_nonneg.mpr hMΩ
  have hlt : Real.sqrt (1 - 8 * α * M) ^ 2 < Real.sqrt (1 - 8 * α * (M - Ω)) ^ 2 := by
    rw [Real.sq_sqrt hdiscM, Real.sq_sqrt hdiscMΩ]
    nlinarith
  have hsqrt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω)) := by
    nlinarith [Real.sqrt_nonneg (1 - 8 * α * M), Real.sqrt_nonneg (1 - 8 * α * (M - Ω))]
  rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Refutation of the `w = -2 / 3` outer-branch horizon ordering claim: for `α > 0`, `Ω > 0`,
and `8 α M ≤ 1`, the post-emission `+` branch root strictly exceeds the initial `+` branch
root. -/
theorem horizonOutTwoThirdsPlus_gt_horizonInTwoThirdsPlus {M Ω α : ℝ} (hα : 0 < α)
    (hΩ : 0 < Ω) (hM : 8 * α * M ≤ 1) :
    horizonInTwoThirdsPlus M α < horizonOutTwoThirdsPlus M Ω α := by
  have hdiscM : 0 ≤ 1 - 8 * α * M := sub_nonneg.mpr hM
  have hlt : 1 - 8 * α * M < 1 - 8 * α * (M - Ω) := by nlinarith
  have hsqrt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω)) :=
    Real.sqrt_lt_sqrt hdiscM hlt
  rw [horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Direct negation of `r_out < r_in` for the Kiselev `w = -2 / 3` `+` branch roots. -/
theorem horizonTwoThirdsPlus_out_lt_in_false {M Ω α : ℝ} (hα : 0 < α) (hΩ : 0 < Ω)
    (hM : 8 * α * M ≤ 1) : ¬ (horizonOutTwoThirdsPlus M Ω α < horizonInTwoThirdsPlus M α) :=
  not_lt_of_gt (horizonOutTwoThirdsPlus_gt_horizonInTwoThirdsPlus hα hΩ hM)

/-! ### Painlevé–Gullstrand Metric and Radial Null Geodesics -/

section
open Matrix

/-- Pullback of the Schwarzschild-type metric under the general radial time translation
`t = T - ξ(r)`. -/
theorem pgCoordinateTransform_metric_eq (f ξ' r θ : ℝ) (hf : f ≠ 0) :
    (pgCoordinateJacobian ξ')ᵀ * schwarzschildMetricMatrix f r θ * pgCoordinateJacobian ξ' =
      pgTransformedMetricMatrix f ξ' r θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      pgCoordinateJacobian_apply, schwarzschildMetricMatrix_apply,
      pgTransformedMetricMatrix_apply, Fin.isValue] <;> norm_num <;>
    exact mul_left_cancel₀ hf (by ring)

end

/-- The transformed radial metric coefficient equals `1` if and only if
`ξ' ^ 2 = (1 - f) / f ^ 2`. -/
theorem pgTransformedMetricMatrix_rr_eq_one_iff {f : ℝ} (hf : f ≠ 0) (ξ' r θ : ℝ) :
    pgTransformedMetricMatrix f ξ' r θ 1 1 = 1 ↔ ξ' ^ 2 = (1 - f) / f ^ 2 := by
  simp only [pgTransformedMetricMatrix_apply, Fin.isValue]
  norm_num
  constructor
  · intro h
    field_simp [hf]
    have h' : 1 - f ^ 2 * ξ' ^ 2 = f := by
      calc
        1 - f ^ 2 * ξ' ^ 2 = f * (f⁻¹ - f * ξ' ^ 2) := by field_simp [hf]
        _ = f * 1 := by rw [h]
        _ = f := mul_one f
    linarith
  · intro h
    field_simp [hf] at h ⊢
    linear_combination -h

/-- Choosing `ξ' = √(1 - f) / f` reduces the transformed metric to the Painlevé–Gullstrand
metric tensor. -/
theorem pgTransformedMetricMatrix_eq_pgMetricMatrix {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1)
    (r θ : ℝ) :
    pgTransformedMetricMatrix f (Real.sqrt (1 - f) / f) r θ = pgMetricMatrix f r θ := by
  have hf : f ≠ 0 := hf0.ne'
  have hsq : Real.sqrt (1 - f) ^ 2 = 1 - f := Real.sq_sqrt (sub_nonneg.mpr hf1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pgTransformedMetricMatrix_apply, pgMetricMatrix_apply, Fin.isValue] <;>
    norm_num
  · field_simp [hf]
  · field_simp [hf]
  · calc
      f⁻¹ - f * (Real.sqrt (1 - f) / f) ^ 2 = f⁻¹ - Real.sqrt (1 - f) ^ 2 / f := by
        field_simp [hf]
      _ = f⁻¹ - (1 - f) / f := by rw [hsq]
      _ = 1 := by field_simp [hf]; ring

/-- Characterization of outgoing and ingoing radial null geodesic coordinate velocities
`dr / dT` from the Painlevé–Gullstrand null condition. -/
theorem radialNullGeodesic_eq_zero_iff {f : ℝ} (hf : f ≤ 1) (rdot : ℝ) :
    rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot - f = 0 ↔
      rdot = radialNullVelocityOut f ∨ rdot = radialNullVelocityIn f := by
  have hsq : Real.sqrt (1 - f) ^ 2 = 1 - f := Real.sq_sqrt (sub_nonneg.mpr hf)
  have hfac :
      rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot - f =
        (rdot - radialNullVelocityOut f) * (rdot - radialNullVelocityIn f) := by
    rw [radialNullVelocityOut_def, radialNullVelocityIn_def]
    linear_combination -hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Massive Particle Painlevé–Gullstrand Geodesic Kinematics -/

/-- Equivalence between the transformed Schwarzschild-coordinate massive geodesic Lagrangian
and `massivePGLagrangian`. -/
theorem massivePGLagrangian_eq_schwarzschild {m f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1)
    (Tdot rdot θdot φdot r θ : ℝ) :
    massivePGLagrangian m f Tdot rdot θdot φdot r θ =
      m / 2 *
        (-f * (Tdot - Real.sqrt (1 - f) / f * rdot) ^ 2 + f⁻¹ * rdot ^ 2 +
          r ^ 2 * θdot ^ 2 + r ^ 2 * Real.sin θ ^ 2 * φdot ^ 2) := by
  have hf : f ≠ 0 := hf0.ne'
  have hsq : Real.sqrt (1 - f) ^ 2 = 1 - f := Real.sq_sqrt (sub_nonneg.mpr hf1)
  rw [massivePGLagrangian_def]
  have hcross :
      -f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot =
        -f * (Tdot - Real.sqrt (1 - f) / f * rdot) ^ 2 + f⁻¹ * rdot ^ 2 := by
    field_simp [hf]
    linear_combination rdot ^ 2 * hsq
  linear_combination m / 2 * hcross

/-- Solving the conserved conjugate momentum `P_T = -Ω` for `Tdot = dT / dτ`. -/
theorem massivePGLagrangian_conjMomentum_iff {m f Tdot rdot Ω : ℝ} (hm : m ≠ 0) (hf : f ≠ 0) :
    m * (-f * Tdot + Real.sqrt (1 - f) * rdot) = -Ω ↔
      Tdot = (Real.sqrt (1 - f) * rdot + Ω / m) / f := by
  constructor
  · intro h
    field_simp [hm, hf]
    linear_combination -h
  · intro h
    rw [h]
    field_simp [hm, hf]
    ring

/-- Explicit counterexample to the printed `√(1 - 2 f)` cross-term typo in the massive
Painlevé–Gullstrand geodesic Lagrangian and its conjugate momentum relation. -/
theorem massivePGLagrangianTypo_refutation :
    ∃ m f Tdot rdot Ω : ℝ,
      0 < m ∧ 0 < f ∧ f ≤ 1 / 2 ∧
        m * (-f * Tdot + Real.sqrt (1 - 2 * f) * rdot) = -Ω ∧
        Tdot ≠ (Real.sqrt (1 - f) * rdot + Ω / m) / f := by
  refine ⟨1, 1 / 2, 0, 1, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · have hpos : 0 < (Real.sqrt (1 - 1 / 2 : ℝ) * 1 + 0 / 1) / (1 / 2) := by
      have : (0 : ℝ) < 1 - 1 / 2 := by norm_num
      positivity
    exact hpos.ne

/-- Radial timelike four-velocity normalization `g(u, u) = -1` under `P_T = -Ω`. -/
theorem massiveFourVelocity_eq_neg_one_iff {m f rdot Ω : ℝ} (hm : m ≠ 0) (hΩ : Ω ≠ 0)
    (hf0 : f ≠ 0) (hf1 : f ≤ 1) :
    let Tdot := (Real.sqrt (1 - f) * rdot + Ω / m) / f;
    -f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot = -1 ↔
      rdot ^ 2 = (Ω / m) ^ 2 * (1 - (m ^ 2 / Ω ^ 2) * f) := by
  intro Tdot
  have hsq : Real.sqrt (1 - f) ^ 2 = 1 - f := Real.sq_sqrt (sub_nonneg.mpr hf1)
  have hid :
      f * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot) =
        rdot ^ 2 - (Ω / m) ^ 2 := by
    dsimp [Tdot]
    field_simp [hm, hf0]
    linear_combination rdot ^ 2 * m ^ 2 * hsq
  have hrhs : (Ω / m) ^ 2 * (1 - (m ^ 2 / Ω ^ 2) * f) = (Ω / m) ^ 2 - f := by
    field_simp [hm, hΩ]
  rw [hrhs]
  constructor
  · intro h
    have hmul : rdot ^ 2 - (Ω / m) ^ 2 = -f := by
      calc
        rdot ^ 2 - (Ω / m) ^ 2 =
            f * (-f * Tdot ^ 2 + rdot ^ 2 + 2 * Real.sqrt (1 - f) * rdot * Tdot) := hid.symm
        _ = f * (-1) := by rw [h]
        _ = -f := by ring
    linarith
  · intro h
    apply mul_left_cancel₀ hf0
    rw [hid, h]
    ring

/-- Substitution of `massiveRadialVel` into the conjugate-momentum formula yields
`massivePGTdot`. -/
theorem massivePGTdot_eq_of_radialVel {m Ω f : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hf : f ≠ 0) :
    (Real.sqrt (1 - f) * massiveRadialVel m Ω f + Ω / m) / f = massivePGTdot m Ω f := by
  rw [massiveRadialVel_def, massivePGTdot_def]
  apply div_eq_div_iff hf hf |>.mpr
  apply mul_left_cancel₀ (mul_ne_zero hm.ne' hΩ.ne')
  ring

/-- Outgoing massive particle coordinate velocity expressed as `(dr / dτ) / (dT / dτ)`. -/
theorem massiveRadialVel_div_massivePGTdot {m Ω f : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hf : f ≠ 0)
    (hden : 1 + Real.sqrt (1 - f) * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f) ≠ 0) :
    massiveRadialVel m Ω f / massivePGTdot m Ω f = massiveCoordVel f m Ω := by
  set s1 : ℝ := Real.sqrt (1 - f)
  set s2 : ℝ := Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)
  have hden' : s1 * s2 + 1 ≠ 0 := by rwa [add_comm]
  rw [massiveRadialVel_def, massivePGTdot_def, massiveCoordVel_def]
  change ((Ω / m) * s2) / ((Ω / m) * (s1 * s2 + 1) / f) = (f * s2) / (1 + s1 * s2)
  have hq : Ω / m ≠ 0 := div_ne_zero hΩ.ne' hm.ne'
  rw [div_eq_div_iff (div_ne_zero (mul_ne_zero hq hden') hf) hden]
  field_simp [hf]
  ring

/-- Splitting the reciprocal massive coordinate velocity `1 / v_c` into its singular and
regular summands. -/
theorem massiveCoordVel_inv_split {f m Ω : ℝ} (hf : f ≠ 0)
    (hsqrt : Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f) ≠ 0) :
    (massiveCoordVel f m Ω)⁻¹ =
      1 / (f * Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)) + Real.sqrt (1 - f) / f := by
  set s : ℝ := Real.sqrt (1 - (m ^ 2 / Ω ^ 2) * f)
  rw [massiveCoordVel_def, inv_div]
  change (1 + Real.sqrt (1 - f) * s) / (f * s) = 1 / (f * s) + Real.sqrt (1 - f) / f
  field_simp [hf, hsqrt]

end Papers.arxiv_2408_15711

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.InvariantEigenpairs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp

/-!
# Distinguished Invariant-Line States and 1D Viscous-Profile Reduction

Formalizes the remainder of Section 4.2 of `arXiv:2412.04439` and the 2D-to-1D traveling-wave
reduction along the invariant lines `[G, D]`, `[W, E]`, and `[O, B]`:

1. **Distinguished states**: umbilic evaluation `invState_sUmbilic`, fast double contact map
   `doubleContactMap` and pair `sFastDoubleLeft` / `sFastDoubleRight`
   (`Remark \ref{rem:DoubleContact}`), opposite-edge extensions `sB1` / `sB2` (`\eqref{eq:extenD}`),
   and the umbilic extension `sB0 = 1 / 2` (`Remark \ref{rem:D0E0B0}`).
2. **Viscous profile invariance and transverse trapping**: equivalence between 2D viscous
   profiles on an invariant line and 1D scalar heteroclinics (`ODE.IsScalarHeteroclinic`), and
   transverse trapping via `ODE.eq_zero_along_orbit_of_linear_invariant_nonneg`.

## Main declarations

* `invState_sUmbilic`, `lambdaA_sUmbilic`, `lambdaB_sUmbilic`, `lambdaA_eq_lambdaB_iff`.
* `doubleContactMap`, `sFastDoubleLeft`, `sFastDoubleRight`,
  `reducedRH_lambdaA_iff_eq_doubleContactMap`, `lambdaA_doubleContactMap_sub_lambdaB`,
  `inFastDoubleContactLocus_sFastDouble`.
* `sB1`, `sB2`, `sB2_lt_sB1_lt_sUmbilic`, `ext1_iff`, `ext2_iff`, `sB0`,
  `reducedRH_two_sUmbilic_iff`, `sB0_satisfies_umbilic_extension`.
* `isViscousProfile_id_invState_iff`, `eq_invState_along_viscousProfile_of_crossing`.

## Source correspondence

* `main.tex` Section 4.2 (`\eqref{eq:umbilic}`–`\eqref{eq:D01}`,
  `Remark \ref{rem:DoubleContact}`, `Remark \ref{rem:D0E0B0}`) and Section 5 traveling-wave
  invariance.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Distinguished States along Invariant Lines -/

section DistinguishedStates

/-- Evaluating `invState` at `s_U = ν_Γ / (1 + ν_Γ)` recovers `umbilicPoint`
(`\eqref{eq:umbilic}`). -/
theorem invState_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    invState μw μo μg Γ (sUmbilic (viscRatio μw μo μg Γ)) = umbilicPoint μw μo μg := by
  have hsum : μw + μo + μg ≠ 0 := by linarith
  ext i; cases Γ
  · have hwo : μw + μo ≠ 0 := by linarith
    fin_cases i <;> simp only [Fin.reduceFinMk, invState_gas_zero, invState_gas_one,
      sUmbilic_apply, viscRatio_apply, effVisc_gas, gammaVisc_gas, umbilicPoint_zero,
      umbilicPoint_one] <;> field_simp [hμg.ne', hwo, hsum] <;> ring
  · have hog : μo + μg ≠ 0 := by linarith
    fin_cases i <;> simp only [Fin.reduceFinMk, invState_water_zero, invState_water_one,
      sUmbilic_apply, viscRatio_apply, effVisc_water, gammaVisc_water, umbilicPoint_zero,
      umbilicPoint_one] <;> field_simp [hμw.ne', hog, hsum] <;> ring
  · have hwg : μw + μg ≠ 0 := by linarith
    fin_cases i <;> simp only [Fin.reduceFinMk, invState_oil_zero, invState_oil_one,
      sUmbilic_apply, viscRatio_apply, effVisc_oil, gammaVisc_oil, umbilicPoint_zero,
      umbilicPoint_one] <;> field_simp [hμo.ne', hwg, hsum] <;> ring

/-- At the umbilic point, `λ_a(s_U) = 2`. -/
theorem lambdaA_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    lambdaA μw μo μg Γ (sUmbilic (viscRatio μw μo μg Γ)) = 2 := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have h1 : 1 + viscRatio μw μo μg Γ ≠ 0 := by linarith
  rw [lambdaA_eq_reduced hμw hμo hμg Γ, sUmbilic_apply, reducedDenom_apply]
  field_simp [hν.ne', h1]; ring

/-- At the umbilic point, `λ_b(s_U) = 2`. -/
theorem lambdaB_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    lambdaB μw μo μg Γ (sUmbilic (viscRatio μw μo μg Γ)) = 2 := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have h1 : 1 + viscRatio μw μo μg Γ ≠ 0 := by linarith
  rw [lambdaB_eq_reduced hμw hμo hμg Γ, sUmbilic_apply, reducedDenom_apply]
  field_simp [hν.ne', h1]; ring

/-- For `s ≠ 0`, `λ_a(s) = λ_b(s)` holds if and only if `s = s_U` (`\eqref{eq:umbilic}`). -/
theorem lambdaA_eq_lambdaB_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ} (hs : s ≠ 0) :
    lambdaA μw μo μg Γ s = lambdaB μw μo μg Γ s ↔ s = sUmbilic (viscRatio μw μo μg Γ) := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hD := (reducedDenom_pos hν s).ne'
  have h1 : 1 + viscRatio μw μo μg Γ ≠ 0 := by linarith
  rw [← sub_eq_zero, lambdaA_sub_lambdaB hμw hμo hμg Γ s, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hD), mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)), sub_eq_zero, sUmbilic_apply]
  exact ⟨fun h ↦ (eq_div_iff h1).mpr (by linarith), fun h ↦ by rw [h]; field_simp [h1]⟩

/-- Conjugate map `s₁ ↦ s₁ ν / (2 s₁^2 (ν + 1) - 2 ν s₁ + ν)` (`\eqref{eq:douiblecon1}`). -/
def doubleContactMap (ν s : ℝ) : ℝ :=
  s * ν / (2 * s ^ 2 * (ν + 1) - 2 * ν * s + ν)

lemma doubleContactMap_def :
    doubleContactMap = fun ν s ↦ s * ν / (2 * s ^ 2 * (ν + 1) - 2 * ν * s + ν) := (rfl)
@[simp] lemma doubleContactMap_apply (ν s : ℝ) :
    doubleContactMap ν s = s * ν / (2 * s ^ 2 * (ν + 1) - 2 * ν * s + ν) := (rfl)

private lemma doubleContactDenom_pos {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    0 < 2 * s ^ 2 * (ν + 1) - 2 * ν * s + ν := by
  have h1 : 0 < ν + 1 := by linarith
  nlinarith [sq_nonneg (2 * (ν + 1) * s - ν), mul_pos hν (by linarith : 0 < ν + 2)]

/-- Algebraic characterization `\eqref{eq:douiblecon1}`: for `s₁ ≠ s₂`, a shock from `s₁` to `s₂`
has speed `λ_a(s₂)` iff `s₂ = doubleContactMap ν_Γ s₁`. -/
theorem reducedRH_lambdaA_iff_eq_doubleContactMap {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s₁ s₂ : ℝ}
    (hne : s₁ ≠ s₂) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ))
        (lambdaA μw μo μg Γ s₂) s₁ s₂ ↔
      s₂ = doubleContactMap (viscRatio μw μo μg Γ) s₁ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hD₂ := (reducedDenom_pos hν s₂).ne'
  have hQ := (doubleContactDenom_pos hν s₁).ne'
  rw [reducedRH_identity_iff hν hne, lambdaA_eq_reduced hμw hμo hμg Γ s₂, doubleContactMap_apply]
  have hlhs : 2 * s₂ / reducedDenom ν s₂ / ν * reducedDenom ν s₁ * reducedDenom ν s₂ =
      2 * s₂ * reducedDenom ν s₁ / ν := by field_simp [hν.ne', hD₂]
  rw [hlhs, div_eq_iff hν.ne', eq_div_iff hQ]
  simp only [reducedDenom_apply]; constructor <;> intro h <;> linarith

/-- Polynomial factorization `\eqref{eqDoubleC3}` for `λ_a(doubleContactMap ν_Γ s₁) - λ_b(s₁)`. -/
theorem lambdaA_doubleContactMap_sub_lambdaB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s₁ : ℝ) :
    let ν := viscRatio μw μo μg Γ
    lambdaA μw μo μg Γ (doubleContactMap ν s₁) - lambdaB μw μo μg Γ s₁ =
      2 * (s₁ * (ν + 1) - ν) * (2 * s₁ ^ 2 * (ν + 1) - ν) * s₁ ^ 2 /
        ((reducedDenom ν s₁) ^ 2 * (4 * (ν + 1) * s₁ ^ 2 - 4 * ν * s₁ + ν)) := by
  intro ν
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hD₁ := (reducedDenom_pos hν s₁).ne'
  have hQ := (doubleContactDenom_pos hν s₁).ne'
  have hR : 0 < 4 * (ν + 1) * s₁ ^ 2 - 4 * ν * s₁ + ν := by
    have : 4 * (ν + 1) * s₁ ^ 2 - 4 * ν * s₁ + ν = ν * (2 * s₁ - 1) ^ 2 + 4 * s₁ ^ 2 := by ring
    rw [this]; by_cases hs : s₁ = 0
    · subst hs; simpa using hν
    · linarith [show 0 < 4 * s₁ ^ 2 by positivity, show 0 ≤ ν * (2 * s₁ - 1) ^ 2 by positivity]
  let Q : ℝ := 2 * s₁ ^ 2 * (ν + 1) - 2 * ν * s₁ + ν
  let R : ℝ := 4 * (ν + 1) * s₁ ^ 2 - 4 * ν * s₁ + ν
  have hDR : reducedDenom ν (doubleContactMap ν s₁) = ν * reducedDenom ν s₁ * R / Q ^ 2 := by
    simp only [doubleContactMap_apply, reducedDenom_apply]
    change (s₁ * ν / Q) ^ 2 + ν * (1 - s₁ * ν / Q) ^ 2 =
      ν * (s₁ ^ 2 + ν * (1 - s₁) ^ 2) * R / Q ^ 2
    have h1Q : 1 - s₁ * ν / Q = (Q - s₁ * ν) / Q := by rw [sub_div, div_self hQ]
    rw [h1Q, div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hQ)]
    have hmul : ((s₁ * ν) ^ 2 / Q ^ 2 + ν * ((Q - s₁ * ν) ^ 2 / Q ^ 2)) * Q ^ 2 =
        (s₁ * ν) ^ 2 + ν * (Q - s₁ * ν) ^ 2 := by
      rw [add_mul, mul_assoc ν, div_mul_cancel₀ _ (pow_ne_zero 2 hQ),
        div_mul_cancel₀ _ (pow_ne_zero 2 hQ)]
    rw [hmul]; simp only [Q, R]; ring
  rw [lambdaA_eq_reduced hμw hμo hμg Γ, lambdaB_eq_reduced hμw hμo hμg Γ, hDR,
    doubleContactMap_apply]
  change 2 * (s₁ * ν / Q) / (ν * reducedDenom ν s₁ * R / Q ^ 2) -
      2 * ν * s₁ * (1 - s₁) / (reducedDenom ν s₁) ^ 2 =
    2 * (s₁ * (ν + 1) - ν) * (2 * s₁ ^ 2 * (ν + 1) - ν) * s₁ ^ 2 /
      ((reducedDenom ν s₁) ^ 2 * R)
  have h1 : 2 * (s₁ * ν / Q) / (ν * reducedDenom ν s₁ * R / Q ^ 2) =
      2 * s₁ * Q / (reducedDenom ν s₁ * R) := by field_simp [hν.ne', hD₁, hR.ne', hQ]
  rw [h1, div_sub_div _ _ (mul_ne_zero hD₁ hR.ne') (pow_ne_zero 2 hD₁),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hD₁ hR.ne') (pow_ne_zero 2 hD₁))
      (mul_ne_zero (pow_ne_zero 2 hD₁) hR.ne')]
  simp only [reducedDenom_apply, Q]; ring

/-- Left fast double contact state `s_{\mathcal{Y}^Γ} = (1 / 2) √(2 ν / (ν + 1))`
(`\eqref{eq:DoubleContactExp}`). -/
def sFastDoubleLeft (ν : ℝ) : ℝ := (1 / 2) * Real.sqrt (2 * ν / (ν + 1))

lemma sFastDoubleLeft_def :
    sFastDoubleLeft = fun ν ↦ (1 / 2) * Real.sqrt (2 * ν / (ν + 1)) := (rfl)
@[simp] lemma sFastDoubleLeft_apply (ν : ℝ) :
    sFastDoubleLeft ν = (1 / 2) * Real.sqrt (2 * ν / (ν + 1)) := (rfl)

/-- Right fast double contact state `s_{Y^Γ} = (ν + √(2 ν (ν + 1))) / (2 (ν + 2))`
(`\eqref{eq:DoubleContactExp}`). -/
def sFastDoubleRight (ν : ℝ) : ℝ := (ν + Real.sqrt (2 * ν * (ν + 1))) / (2 * (ν + 2))

lemma sFastDoubleRight_def :
    sFastDoubleRight = fun ν ↦ (ν + Real.sqrt (2 * ν * (ν + 1))) / (2 * (ν + 2)) := (rfl)
@[simp] lemma sFastDoubleRight_apply (ν : ℝ) :
    sFastDoubleRight ν = (ν + Real.sqrt (2 * ν * (ν + 1))) / (2 * (ν + 2)) := (rfl)

private lemma sFastDoubleLeft_sq {ν : ℝ} (hν : 0 < ν) :
    2 * (sFastDoubleLeft ν) ^ 2 * (ν + 1) = ν := by
  have h1 : 0 < ν + 1 := by linarith
  have hsq : Real.sqrt (2 * ν / (ν + 1)) ^ 2 = 2 * ν / (ν + 1) :=
    Real.sq_sqrt (div_nonneg (by positivity) h1.le)
  rw [sFastDoubleLeft_apply, mul_pow, hsq]; field_simp [h1.ne']

/-- `doubleContactMap ν` sends `sFastDoubleLeft ν` to `sFastDoubleRight ν`. -/
theorem doubleContactMap_sFastDoubleLeft {ν : ℝ} (hν : 0 < ν) :
    doubleContactMap ν (sFastDoubleLeft ν) = sFastDoubleRight ν := by
  have h1 : 0 < ν + 1 := by linarith
  have hQ := (doubleContactDenom_pos hν (sFastDoubleLeft ν)).ne'
  have hsq := sFastDoubleLeft_sq hν
  have hQeq : 2 * (sFastDoubleLeft ν) ^ 2 * (ν + 1) - 2 * ν * sFastDoubleLeft ν + ν =
      2 * ν * (1 - sFastDoubleLeft ν) := by linarith
  set r1 := Real.sqrt (2 * ν / (ν + 1))
  set r2 := Real.sqrt (2 * ν * (ν + 1))
  have hrel : r1 * (ν + 1) = r2 := by
    have hm := Real.sqrt_mul (div_nonneg (by linarith : 0 ≤ 2 * ν) h1.le) ((ν + 1) ^ 2)
    rw [Real.sqrt_sq h1.le] at hm
    rw [← hm]; congr 1; field_simp [h1.ne']
  have hrr : r1 * r2 = 2 * ν := by
    have hr1_sq : r1 ^ 2 = 2 * ν / (ν + 1) := Real.sq_sqrt (div_nonneg (by positivity) h1.le)
    calc r1 * r2 = r1 * (r1 * (ν + 1)) := by rw [hrel]
      _ = r1 ^ 2 * (ν + 1) := by ring
      _ = 2 * ν := by rw [hr1_sq]; field_simp [h1.ne']
  rw [doubleContactMap_apply, hQeq, sFastDoubleRight_apply,
    div_eq_div_iff (by rw [← hQeq]; exact hQ) (by positivity)]
  have hL : sFastDoubleLeft ν * ν * (2 * (ν + 2)) = ν * (r1 * ν + 2 * r1) := by
    rw [sFastDoubleLeft_apply]; ring
  have hR : (ν + r2) * (2 * ν * (1 - sFastDoubleLeft ν)) =
      ν * (2 * ν + 2 * r2 - ν * r1 - r1 * r2) := by
    rw [sFastDoubleLeft_apply]; ring
  rw [hL, hR, hrr, ← hrel]; ring

/-- Speed equality `λ_b(s_{\mathcal{Y}^Γ}) = λ_a(s_{Y^Γ})` (`\eqref{eqDoubleC}`). -/
theorem lambdaB_sFastDoubleLeft_eq_lambdaA_sFastDoubleRight {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    lambdaB μw μo μg Γ (sFastDoubleLeft (viscRatio μw μo μg Γ)) =
      lambdaA μw μo μg Γ (sFastDoubleRight (viscRatio μw μo μg Γ)) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hdiff := lambdaA_doubleContactMap_sub_lambdaB hμw hμo hμg Γ (sFastDoubleLeft ν)
  change lambdaA μw μo μg Γ (doubleContactMap ν (sFastDoubleLeft ν)) -
      lambdaB μw μo μg Γ (sFastDoubleLeft ν) = _ at hdiff
  rw [doubleContactMap_sFastDoubleLeft hν, sFastDoubleLeft_sq hν, sub_self, mul_zero,
    zero_mul, zero_div] at hdiff
  linarith

/-- Rankine–Hugoniot relation between `sFastDoubleLeft` and `sFastDoubleRight` at speed
`λ_b(sFastDoubleLeft) = λ_a(sFastDoubleRight)` (`\eqref{eqDoubleC}`). -/
theorem reducedRH_sFastDoubleLeft_sFastDoubleRight {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ))
      (lambdaB μw μo μg Γ (sFastDoubleLeft (viscRatio μw μo μg Γ)))
      (sFastDoubleLeft (viscRatio μw μo μg Γ))
      (sFastDoubleRight (viscRatio μw μo μg Γ)) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  rw [lambdaB_sFastDoubleLeft_eq_lambdaA_sFastDoubleRight hμw hμo hμg Γ]
  by_cases heq : sFastDoubleLeft ν = sFastDoubleRight ν
  · rw [heq, MeasureTheory.satisfiesRankineHugoniot_iff]; simp
  · exact (reducedRH_lambdaA_iff_eq_doubleContactMap hμw hμo hμg Γ heq).mpr
      (doubleContactMap_sFastDoubleLeft hν).symm

/-- Position of `sFastDoubleLeft` and `sFastDoubleRight` relative to `sUmbilic` for `1 < ν ≤ 8`
(`Remark \ref{rem:DoubleContact}`). -/
theorem sFastDouble_bounds {ν : ℝ} (h1 : 1 < ν) (h8 : ν ≤ 8) :
    0 < sFastDoubleLeft ν ∧ sFastDoubleLeft ν < sUmbilic ν ∧
      sUmbilic ν < sFastDoubleRight ν ∧ sFastDoubleRight ν ≤ 1 := by
  have hν : 0 < ν := by linarith
  have hL0 : 0 < sFastDoubleLeft ν := by
    rw [sFastDoubleLeft_apply]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
  have hLU : sFastDoubleLeft ν < sUmbilic ν := by
    rw [sFastDoubleLeft_apply, sUmbilic_apply]
    have hsq1 : ((1 / 2) * Real.sqrt (2 * ν / (ν + 1))) ^ 2 = ν / (2 * (ν + 1)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [(by linarith : ν + 1 ≠ 0)]
    have hlt_sq : ν / (2 * (ν + 1)) < (ν / (1 + ν)) ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (by linarith : 0 < 2 * (ν + 1)) (by positivity)]
      nlinarith
    rw [← hsq1] at hlt_sq
    exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg hν.le (by linarith)) hlt_sq
  have hsq2 : Real.sqrt (2 * ν * (ν + 1)) ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have hUR : sUmbilic ν < sFastDoubleRight ν := by
    rw [sUmbilic_apply, sFastDoubleRight_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hsq : (ν * (ν + 3)) ^ 2 < (Real.sqrt (2 * ν * (ν + 1)) * (1 + ν)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq2]; nlinarith [sq_nonneg (ν - 1)]
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    nlinarith
  have hR1 : sFastDoubleRight ν ≤ 1 := by
    rw [sFastDoubleRight_apply, div_le_one (by linarith)]
    have hsq : Real.sqrt (2 * ν * (ν + 1)) ^ 2 ≤ (ν + 4) ^ 2 := by rw [hsq2]; nlinarith
    linarith [le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hsq]
  exact ⟨hL0, hLU, hUR, hR1⟩

/-- For `1 < ν_Γ ≤ 8`, the states `sFastDoubleLeft` and `sFastDoubleRight` belong to the fast
double contact locus (`Remark \ref{rem:DoubleContact}`, `\eqref{Doubledef}`). -/
theorem inFastDoubleContactLocus_sFastDouble {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h1 : 1 < viscRatio μw μo μg Γ) (h8 : viscRatio μw μo μg Γ ≤ 8) :
    InFastDoubleContactLocus μw μo μg
        (invState μw μo μg Γ (sFastDoubleLeft (viscRatio μw μo μg Γ))) ∧
      InFastDoubleContactLocus μw μo μg
        (invState μw μo μg Γ (sFastDoubleRight (viscRatio μw μo μg Γ))) := by
  set ν := viscRatio μw μo μg Γ
  obtain ⟨hL0, hLU, hUR, hR1⟩ := sFastDouble_bounds h1 h8
  have hU := sUmbilic_mem_Ioo (viscRatio_pos hμw hμo hμg Γ)
  have hLm : sFastDoubleLeft ν ∈ Icc (0 : ℝ) 1 := ⟨hL0.le, (hLU.trans hU.2).le⟩
  have hRm : sFastDoubleRight ν ∈ Icc (0 : ℝ) 1 := ⟨(hU.1.trans hUR).le, hR1⟩
  have hLf := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hLU.le).2
  have hRf := (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hUR.le).2
  have hsp := lambdaB_sFastDoubleLeft_eq_lambdaA_sFastDoubleRight hμw hμo hμg Γ
  have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ _ _ _).mpr
    (reducedRH_sFastDoubleLeft_sFastDoubleRight hμw hμo hμg Γ)
  have hRHs : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
      (lambdaB μw μo μg Γ (sFastDoubleLeft ν))
      (invState μw μo μg Γ (sFastDoubleRight ν)) (invState μw μo μg Γ (sFastDoubleLeft ν)) := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH ⊢
    rw [← neg_sub (coreyFlux μw μo μg _), hRH, ← smul_neg, neg_sub]
  have hneLR :
      invState μw μo μg Γ (sFastDoubleRight ν) ≠ invState μw μo μg Γ (sFastDoubleLeft ν) := by
    intro heq
    have heff := (effVisc_pos hμw hμo hμg Γ).ne'
    have hsat := congrArg (effSat Γ) heq
    simp only [effSat_invState heff] at hsat
    linarith [hLU, hUR]
  simp only [inFastDoubleContactLocus_iff, inDoubleContactLocus_iff]
  exact ⟨⟨invState_mem_satTriangle hμw hμo hμg Γ hLm, invState μw μo μg Γ (sFastDoubleRight ν),
      invState_mem_satTriangle hμw hμo hμg Γ hRm, hneLR, lambdaB μw μo μg Γ (sFastDoubleLeft ν),
      hRH, by rw [familySpeed_true, hLf], by rw [familySpeed_true, hRf, hsp]⟩,
    ⟨invState_mem_satTriangle hμw hμo hμg Γ hRm, invState μw μo μg Γ (sFastDoubleLeft ν),
      invState_mem_satTriangle hμw hμo hμg Γ hLm, hneLR.symm,
      lambdaB μw μo μg Γ (sFastDoubleLeft ν), hRHs, by rw [familySpeed_true, hRf, hsp],
      by rw [familySpeed_true, hLf]⟩⟩

/-- Slow left-extension `s_{\mathbb{B}_1} = ν / (2 + ν)` of the opposite-edge intersection
(`\eqref{eq:extenD}`). -/
def sB1 (ν : ℝ) : ℝ := ν / (2 + ν)

lemma sB1_def : sB1 = fun ν ↦ ν / (2 + ν) := (rfl)
@[simp] lemma sB1_apply (ν : ℝ) : sB1 ν = ν / (2 + ν) := (rfl)

/-- Fast left-extension `s_{\mathbb{B}_2} = (√(ν + 1) - 1) / √(ν + 1)` of the opposite-edge
intersection (`\eqref{eq:extenD}`). -/
def sB2 (ν : ℝ) : ℝ := (Real.sqrt (ν + 1) - 1) / Real.sqrt (ν + 1)

lemma sB2_def : sB2 = fun ν ↦ (Real.sqrt (ν + 1) - 1) / Real.sqrt (ν + 1) := (rfl)
@[simp] lemma sB2_apply (ν : ℝ) : sB2 ν = (Real.sqrt (ν + 1) - 1) / Real.sqrt (ν + 1) := (rfl)

/-- Strict increasing ordering `0 < s_{\mathbb{B}_2} < s_{\mathbb{B}_1} < s_U < 1` for `ν > 0`
(`\eqref{eq:extenD}`). -/
theorem sB2_lt_sB1_lt_sUmbilic {ν : ℝ} (hν : 0 < ν) :
    0 < sB2 ν ∧ sB2 ν < sB1 ν ∧ sB1 ν < sUmbilic ν ∧ sUmbilic ν < 1 := by
  have hr_pos : 0 < Real.sqrt (ν + 1) := Real.sqrt_pos.mpr (by linarith)
  have hr_gt1 : 1 < Real.sqrt (ν + 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hB2_lt_B1 : sB2 ν < sB1 ν := by
    rw [sB2_apply, sB1_apply, div_lt_div_iff₀ hr_pos (by linarith)]
    have hsq : (2 * Real.sqrt (ν + 1)) ^ 2 < (2 + ν) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    linarith [lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq]
  have hB1_lt_U : sB1 ν < sUmbilic ν := by
    rw [sB1_apply, sUmbilic_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact ⟨div_pos (by linarith) hr_pos, hB2_lt_B1, hB1_lt_U, (sUmbilic_mem_Ioo hν).2⟩

/-- Characterization `\eqref{Ext1}`: for `s ∈ [0, 1)`, `λ_s(s) = σ(s; 1)` iff
`s = s_{\mathbb{B}_1}`. -/
theorem ext1_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
        (slowSpeed μw μo μg (invState μw μo μg Γ s))
        (invState μw μo μg Γ s) (invOpposite μw μo μg Γ) ↔
      s = sB1 (viscRatio μw μo μg Γ) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hD := (reducedDenom_pos hν s).ne'
  rw [← invState_one μw μo μg Γ, satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ,
    reducedRH_identity_iff hν hs.2.ne, reducedDenom_one, mul_one]
  constructor
  · intro hid
    rcases le_or_gt s (sUmbilic ν) with hle | hgt
    · rw [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hle).1,
        lambdaA_eq_reduced hμw hμo hμg Γ s] at hid
      have h1 : 2 * s / reducedDenom ν s / ν * reducedDenom ν s = 2 * s / ν := by
        field_simp [hν.ne', hD]
      rw [h1] at hid
      have h2 : 2 * s / ν = 1 - s := by linarith
      have h3 : 2 * s = ν * (1 - s) := by linarith [(div_eq_iff hν.ne').mp h2]
      rw [sB1_apply, eq_div_iff (by linarith)]; linarith
    · rw [(speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hgt.le).1,
        lambdaB_eq_reduced hμw hμo hμg Γ s] at hid
      have h1 : 2 * ν * s * (1 - s) / reducedDenom ν s ^ 2 / ν * reducedDenom ν s =
          2 * s * (1 - s) / reducedDenom ν s := by field_simp [hν.ne', hD]
      rw [h1] at hid
      have h2 : 2 * s * (1 - s) / reducedDenom ν s = 1 - s := by linarith
      have hq : 2 * s = reducedDenom ν s :=
        mul_right_cancel₀ (sub_ne_zero.mpr hs.2.ne') (by linarith [(div_eq_iff hD).mp h2])
      have hsq : (1 - s) ^ 2 * (ν + 1) = 1 := by simp only [reducedDenom_apply] at hq; linarith
      have hU_lt : 1 - s < 1 / (1 + ν) := by
        rw [sUmbilic_apply] at hgt
        have : 1 - ν / (1 + ν) = 1 / (1 + ν) := by field_simp [(by linarith : 1 + ν ≠ 0)]; ring
        linarith
      have hmul_lt := mul_lt_mul_of_pos_right
        (sq_lt_sq' (by linarith [sub_pos.mpr hs.2]) hU_lt) (by linarith : 0 < ν + 1)
      have heq1 : (1 / (1 + ν)) ^ 2 * (ν + 1) = 1 / (1 + ν) := by
        field_simp [(by linarith : 1 + ν ≠ 0)]; ring
      have hlt1 : 1 / (1 + ν) < 1 := (div_lt_one (by linarith : 0 < 1 + ν)).mpr (by linarith)
      linarith
  · rintro rfl
    have hord := sB2_lt_sB1_lt_sUmbilic hν
    rw [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hord.2.2.1.le).1,
      lambdaA_eq_reduced hμw hμo hμg Γ]
    have hD1 := (reducedDenom_pos hν (sB1 ν)).ne'
    change 2 * sB1 ν / reducedDenom ν (sB1 ν) / ν * reducedDenom ν (sB1 ν) =
      1 + sB1 ν - 2 * 1 * sB1 ν
    simp only [sB1_apply] at hD1 ⊢
    field_simp [hν.ne', (by linarith : 2 + ν ≠ 0), hD1]; ring

/-- Characterization `\eqref{Ext2}`: for `s ∈ [0, 1)`, `λ_f(s) = σ(s; 1)` iff
`s = s_{\mathbb{B}_2}`. -/
theorem ext2_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
        (fastSpeed μw μo μg (invState μw μo μg Γ s))
        (invState μw μo μg Γ s) (invOpposite μw μo μg Γ) ↔
      s = sB2 (viscRatio μw μo μg Γ) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hD := (reducedDenom_pos hν s).ne'
  have hr_pos : 0 < Real.sqrt (ν + 1) := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : Real.sqrt (ν + 1) ^ 2 = ν + 1 := Real.sq_sqrt (by linarith)
  rw [← invState_one μw μo μg Γ, satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ,
    reducedRH_identity_iff hν hs.2.ne, reducedDenom_one, mul_one]
  constructor
  · intro hid
    rcases le_or_gt s (sUmbilic ν) with hle | hgt
    · rw [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hle).2,
        lambdaB_eq_reduced hμw hμo hμg Γ s] at hid
      have h1 : 2 * ν * s * (1 - s) / reducedDenom ν s ^ 2 / ν * reducedDenom ν s =
          2 * s * (1 - s) / reducedDenom ν s := by field_simp [hν.ne', hD]
      rw [h1] at hid
      have h2 : 2 * s * (1 - s) / reducedDenom ν s = 1 - s := by linarith
      have hq : 2 * s = reducedDenom ν s :=
        mul_right_cancel₀ (sub_ne_zero.mpr hs.2.ne') (by linarith [(div_eq_iff hD).mp h2])
      have hsq : ((1 - s) * Real.sqrt (ν + 1)) ^ 2 = 1 ^ 2 := by
        rw [mul_pow, hr_sq]; simp only [reducedDenom_apply] at hq; linarith
      have heq1 := (sq_eq_sq₀ (mul_nonneg (sub_nonneg.mpr hs.2.le) hr_pos.le) zero_le_one).mp hsq
      rw [sB2_apply, eq_div_iff hr_pos.ne']; linarith
    · rw [(speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hgt.le).2,
        lambdaA_eq_reduced hμw hμo hμg Γ s] at hid
      have h1 : 2 * s / reducedDenom ν s / ν * reducedDenom ν s = 2 * s / ν := by
        field_simp [hν.ne', hD]
      rw [h1] at hid
      have h2 : 2 * s / ν = 1 - s := by linarith
      have h3 : 2 * s = ν * (1 - s) := by linarith [(div_eq_iff hν.ne').mp h2]
      have hsB1 : s = sB1 ν := by rw [sB1_apply, eq_div_iff (by linarith)]; linarith
      linarith [(sB2_lt_sB1_lt_sUmbilic hν).2.2.1]
  · rintro rfl
    have hord := sB2_lt_sB1_lt_sUmbilic hν
    rw [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ (hord.2.1.trans hord.2.2.1).le).2,
      lambdaB_eq_reduced hμw hμo hμg Γ]
    have hval : reducedDenom ν (sB2 ν) = 2 * sB2 ν := by
      simp only [reducedDenom_apply, sB2_apply]; field_simp [hr_pos.ne']; nlinarith [hr_sq]
    change 2 * ν * sB2 ν * (1 - sB2 ν) / reducedDenom ν (sB2 ν) ^ 2 / ν *
        reducedDenom ν (sB2 ν) = 1 + sB2 ν - 2 * 1 * sB2 ν
    rw [hval]
    have hsB2 : sB2 ν ≠ 0 := hord.1.ne'
    have hD2 : 2 * sB2 ν ≠ 0 := mul_ne_zero two_ne_zero hsB2
    rw [div_div, div_mul_eq_mul_div,
      show 2 * ν * sB2 ν * (1 - sB2 ν) * (2 * sB2 ν) =
        (1 - sB2 ν) * ((2 * sB2 ν) ^ 2 * ν) from by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 hD2) hν.ne')]
    ring

/-- Extension of the umbilic point `s_{\mathbb{B}_0} = 1 / 2` along every invariant line
(`\eqref{eq:D01}`, `Remark \ref{rem:D0E0B0}`). -/
def sB0 : ℝ := 1 / 2

lemma sB0_def : sB0 = 1 / 2 := (rfl)
@[simp] lemma sB0_eq : sB0 = 1 / 2 := (rfl)

/-- Algebraic factorization `\eqref{eq:D01}` of `σ(s; s_U) = 2`. -/
theorem reducedRH_two_sUmbilic_iff {ν s : ℝ} (hν : 0 < ν) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) 2 s (sUmbilic ν) ↔
      (2 * s - 1) * (s * ν + s - ν) = 0 := by
  have h1 : 1 + ν ≠ 0 := by linarith
  by_cases hne : s = sUmbilic ν
  · subst hne; rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    simp only [sub_self, smul_zero, true_iff, sUmbilic_apply]; field_simp [h1]; ring
  · rw [reducedRH_identity_iff hν hne, sUmbilic_apply, show
      reducedDenom ν (ν / (1 + ν)) = ν / (1 + ν) by rw [reducedDenom_apply]; field_simp [h1]; ring,
      reducedDenom_apply]
    have hmul : (2 / ν * (s ^ 2 + ν * (1 - s) ^ 2) * (ν / (1 + ν)) =
        ν / (1 + ν) + s - 2 * (ν / (1 + ν)) * s) ↔
        2 * (s ^ 2 + ν * (1 - s) ^ 2) = ν + s * (1 + ν) - 2 * ν * s := by
      constructor <;> intro h <;> field_simp [hν.ne', h1] at h ⊢ <;> linarith
    rw [hmul]; constructor <;> intro h <;> linarith

/-- Along every invariant line `Γ ∈ {G, W, O}`, `s_{\mathbb{B}_0} = 1 / 2` satisfies the
umbilic extension condition `\eqref{eq:D0}` (`Remark \ref{rem:D0E0B0}`). -/
theorem sB0_satisfies_umbilic_extension {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    slowSpeed μw μo μg (umbilicPoint μw μo μg) = 2 ∧
      fastSpeed μw μo μg (umbilicPoint μw μo μg) = 2 ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) 2
        (invState μw μo μg Γ sB0) (umbilicPoint μw μo μg) := by
  have hsum : μw + μo + μg ≠ 0 := by linarith
  refine ⟨slowSpeed_umbilicPoint hμw.ne' hμo.ne' hμg.ne' hsum,
    fastSpeed_umbilicPoint hμw.ne' hμo.ne' hμg.ne' hsum, ?_⟩
  rw [← invState_sUmbilic hμw hμo hμg Γ, satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ,
    reducedRH_two_sUmbilic_iff (viscRatio_pos hμw hμo hμg Γ), sB0_eq]
  norm_num

end DistinguishedStates

/-! ### 2. Viscous Profile Invariance and Transverse Trapping -/

section ViscousProfileReduction

/-- Restriction of the identity-viscosity traveling-wave vector field to an invariant line. -/
theorem rescaledViscousField_id_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (σ sM s : ℝ) :
    rescaledViscousField (coreyFlux μw μo μg) (fun _ ↦ 1) (invState μw μo μg Γ sM) σ
        (invState μw μo μg Γ s) =
      (reducedFlux (viscRatio μw μo μg Γ) s - reducedFlux (viscRatio μw μo μg Γ) sM -
        σ * (s - sM)) • (invOpposite μw μo μg Γ - invVertex Γ) := by
  rw [rescaledViscousField_apply, Matrix.adjugate_one, Matrix.one_mulVec,
    coreyFlux_invState hμw hμo hμg Γ s, coreyFlux_invState hμw hμo hμg Γ sM,
    invState_sub, invState_sub, smul_smul, ← sub_smul]

/-- Forward invariance of invariant lines for `B = I`: `ξ ↦ invState Γ (γ ξ)` (`γ : ℝ → [0, 1]`)
is a 2D viscous profile iff `γ` is a 1D scalar heteroclinic of the reduced Buckley–Leverett
ODE. -/
theorem isViscousProfile_id_invState_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (σ sM sN : ℝ)
    {γ : ℝ → ℝ} (hγ_mem : ∀ ξ : ℝ, γ ξ ∈ Icc (0 : ℝ) 1) :
    IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1) σ
        (invState μw μo μg Γ sM) (invState μw μo μg Γ sN) (fun ξ ↦ invState μw μo μg Γ (γ ξ)) ↔
      ODE.IsScalarHeteroclinic
        (fun s ↦ reducedFlux (viscRatio μw μo μg Γ) s -
          reducedFlux (viscRatio μw μo μg Γ) sM - σ * (s - sM)) sM sN γ := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  set v : Fin 2 → ℝ := invOpposite μw μo μg Γ - invVertex Γ
  have hlin : ∀ s : ℝ, invState μw μo μg Γ s = invVertex Γ + s • v := fun s ↦ by
    have := invState_sub μw μo μg Γ 0 s; rw [invState_zero, sub_zero] at this
    exact eq_add_of_sub_eq' this
  have hcont_inv : Continuous (invState μw μo μg Γ) := by
    rw [funext hlin]; exact continuous_const.add (continuous_id.smul continuous_const)
  rw [isRescaledViscousProfile_iff, ODE.isScalarHeteroclinic_iff]
  constructor
  · rintro ⟨hode, hbot, htop⟩
    refine ⟨fun ξ ↦ ?_, ?_, ?_⟩
    · have hd := (hode ξ).2
      rw [rescaledViscousField_id_invState hμw hμo hμg Γ] at hd
      have hd_i : ∀ i : Fin 2, HasDerivAt (fun t ↦ invState μw μo μg Γ (γ t) i)
          ((reducedFlux (viscRatio μw μo μg Γ) (γ ξ) -
            reducedFlux (viscRatio μw μo μg Γ) sM - σ * (γ ξ - sM)) * v i) ξ := fun i ↦ by
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt ξ hd
        exact hcomp.congr_deriv (by
          simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]; rfl)
      cases Γ
      · have heff_gas : μw + μo ≠ 0 := by simpa [effVisc_gas] using heff
        have hsum : HasDerivAt ((fun t ↦ invState μw μo μg .gas (γ t) 0) +
            (fun t ↦ invState μw μo μg .gas (γ t) 1))
            ((reducedFlux (viscRatio μw μo μg .gas) (γ ξ) -
              reducedFlux (viscRatio μw μo μg .gas) sM - σ * (γ ξ - sM)) * v 0 +
             (reducedFlux (viscRatio μw μo μg .gas) (γ ξ) -
              reducedFlux (viscRatio μw μo μg .gas) sM - σ * (γ ξ - sM)) * v 1) ξ :=
          HasDerivAt.add (hd_i 0) (hd_i 1)
        have hfn : (fun t ↦ invState μw μo μg .gas (γ t) 0) +
            (fun t ↦ invState μw μo μg .gas (γ t) 1) = γ := funext fun t ↦ by
          have := effSat_invState (μw := μw) (μo := μo) (μg := μg) (Γ := .gas) heff (γ t)
          simpa [effSat_gas] using this
        have hv1 : v 0 + v 1 = 1 := by
          simp only [v, Pi.sub_apply, invOpposite_gas, invVertex_gas, Matrix.cons_val_zero,
            Matrix.cons_val_one, vertexG_zero, vertexG_one, sub_zero]; field_simp [heff_gas]
        rw [hfn] at hsum
        exact hsum.congr_deriv (by rw [← mul_add, hv1, mul_one])
      · have hsub : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) -
            (fun t ↦ invState μw μo μg .water (γ t) 0))
            (0 - (reducedFlux (viscRatio μw μo μg .water) (γ ξ) -
              reducedFlux (viscRatio μw μo μg .water) sM - σ * (γ ξ - sM)) * v 0) ξ :=
          HasDerivAt.sub (hasDerivAt_const ξ (1 : ℝ)) (hd_i 0)
        have hfn : (fun _ : ℝ ↦ (1 : ℝ)) - (fun t ↦ invState μw μo μg .water (γ t) 0) = γ :=
          funext fun t ↦ by simp [invState_water_zero]
        have hv0 : v 0 = -1 := by
          simp only [v, Pi.sub_apply, invOpposite_water, invVertex_water,
            Matrix.cons_val_zero, vertexW_zero]; ring
        rw [hfn] at hsub
        exact hsub.congr_deriv (by rw [hv0]; ring)
      · have hsub : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) -
            (fun t ↦ invState μw μo μg .oil (γ t) 1))
            (0 - (reducedFlux (viscRatio μw μo μg .oil) (γ ξ) -
              reducedFlux (viscRatio μw μo μg .oil) sM - σ * (γ ξ - sM)) * v 1) ξ :=
          HasDerivAt.sub (hasDerivAt_const ξ (1 : ℝ)) (hd_i 1)
        have hfn : (fun _ : ℝ ↦ (1 : ℝ)) - (fun t ↦ invState μw μo μg .oil (γ t) 1) = γ :=
          funext fun t ↦ by simp [invState_oil_one]
        have hv1 : v 1 = -1 := by
          simp only [v, Pi.sub_apply, invOpposite_oil, invVertex_oil,
            Matrix.cons_val_one, Matrix.cons_val_zero, vertexO_one]; ring
        rw [hfn] at hsub
        exact hsub.congr_deriv (by rw [hv1]; ring)
    · simpa [Function.comp_def, effSat_invState heff] using
        ((continuous_effSat Γ).tendsto (invState μw μo μg Γ sM)).comp hbot
    · simpa [Function.comp_def, effSat_invState heff] using
        ((continuous_effSat Γ).tendsto (invState μw μo μg Γ sN)).comp htop
  · rintro ⟨hd, hbot, htop⟩
    refine ⟨fun ξ ↦ ⟨invState_mem_satTriangle hμw hμo hμg Γ (hγ_mem ξ), ?_⟩,
      (hcont_inv.tendsto sM).comp hbot, (hcont_inv.tendsto sN).comp htop⟩
    rw [rescaledViscousField_id_invState hμw hμo hμg Γ,
      show (fun t ↦ invState μw μo μg Γ (γ t)) = fun t ↦ invVertex Γ + γ t • v from
        funext fun t ↦ hlin (γ t)]
    have hadd : HasDerivAt (fun t ↦ invVertex Γ + γ t • v)
        (0 + (reducedFlux (viscRatio μw μo μg Γ) (γ ξ) -
          reducedFlux (viscRatio μw μo μg Γ) sM - σ * (γ ξ - sM)) • v) ξ :=
      HasDerivAt.add (hasDerivAt_const ξ (invVertex Γ)) ((hd ξ).smul_const v)
    exact hadd.congr_deriv (by dsimp only [v]; rw [zero_add])

/-- Transverse factorization of the identity-viscosity traveling-wave vector field when `U⁻`
lies on the invariant line `[Γ, B]`. -/
theorem invFunctional_rescaledViscousField_id {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (σ sM : ℝ)
    (U : Fin 2 → ℝ) :
    invFunctional μw μo μg Γ
        (rescaledViscousField (coreyFlux μw μo μg) (fun _ ↦ 1) (invState μw μo μg Γ sM) σ U) =
      (transverseFactor μw μo μg Γ U - σ) * invFunctional μw μo μg Γ (U - invVertex Γ) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [rescaledViscousField_apply, Matrix.adjugate_one, Matrix.one_mulVec]
  have h1 : coreyFlux μw μo μg U - coreyFlux μw μo μg (invState μw μo μg Γ sM) -
      σ • (U - invState μw μo μg Γ sM) =
      (coreyFlux μw μo μg U - invVertex Γ) -
        (coreyFlux μw μo μg (invState μw μo μg Γ sM) - invVertex Γ) -
        σ • ((U - invVertex Γ) - (invState μw μo μg Γ sM - invVertex Γ)) := by
    abel_nf
  rw [h1]
  simp only [map_sub, map_smul, smul_eq_mul]
  have hF := invFunctional_coreyFlux_sub_invVertex hμw hμo hμg Γ U
  have hM := invFunctional_invState_sub_invVertex heff (reducedFlux (viscRatio μw μo μg Γ) sM)
  have hS := invFunctional_invState_sub_invVertex heff sM
  rw [← coreyFlux_invState hμw hμo hμg Γ sM] at hM
  simp only [map_sub] at hF hM hS
  rw [hF, hM, hS]; ring

/-- Transverse trapping of viscous profiles: any 2D identity-viscosity profile converging to a
right state `invState Γ sN` with `s_U < sN` and `σ < λ_f(invState Γ sN)` stays on the invariant
line `[Γ, B]` and reduces to a 1D scalar heteroclinic orbit. -/
theorem eq_invState_along_viscousProfile_of_crossing {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {σ sM sN : ℝ}
    (hsN : sUmbilic (viscRatio μw μo μg Γ) < sN)
    (hσ : σ < fastSpeed μw μo μg (invState μw μo μg Γ sN))
    {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1) σ
      (invState μw μo μg Γ sM) (invState μw μo μg Γ sN) γ) :
    (∀ ξ : ℝ, invFunctional μw μo μg Γ (γ ξ - invVertex Γ) = 0) ∧
      (∀ ξ : ℝ, γ ξ = invState μw μo μg Γ (effSat Γ (γ ξ)) ∧ effSat Γ (γ ξ) ∈ Icc (0 : ℝ) 1) ∧
      ODE.IsScalarHeteroclinic
        (fun s ↦ reducedFlux (viscRatio μw μo μg Γ) s -
          reducedFlux (viscRatio μw μo μg Γ) sM - σ * (s - sM))
        sM sN (fun ξ ↦ effSat Γ (γ ξ)) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [isRescaledViscousProfile_iff] at hγ
  let V : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦
    rescaledViscousField (coreyFlux μw μo μg) (fun _ ↦ 1) (invState μw μo μg Γ sM) σ
      (x + invVertex Γ)
  let α : (Fin 2 → ℝ) → ℝ := fun x ↦ transverseFactor μw μo μg Γ (x + invVertex Γ) - σ
  let xStar : Fin 2 → ℝ := invState μw μo μg Γ sN - invVertex Γ
  have hα_cont : Continuous α :=
    ((continuous_transverseFactor hμw hμo hμg Γ).comp
      (continuous_id.add continuous_const)).sub continuous_const
  have hα_star_pos : 0 < α xStar := by
    have hfast : fastSpeed μw μo μg (invState μw μo μg Γ sN) = lambdaA μw μo μg Γ sN :=
      (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsN.le).2
    dsimp only [α, xStar]
    rw [sub_add_cancel, transverseFactor_invState hμw hμo hμg Γ sN]
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hα_cont.continuousAt (x := xStar)).eventually (Ioi_mem_nhds hα_star_pos))
  have htrapped : ∀ ξ : ℝ, invFunctional μw μo μg Γ (γ ξ - invVertex Γ) = 0 := by
    refine ODE.eq_zero_along_orbit_of_linear_invariant_nonneg
      (V := V) (U := univ) (φ := invFunctional μw μo μg Γ) (α := α)
      (xStar := xStar) (δ := δ) hδ_pos (invFunctional_invState_sub_invVertex heff sN)
      (fun x _ ↦ by
        dsimp only [V, α]
        simpa [add_sub_cancel_right] using
          invFunctional_rescaledViscousField_id hμw hμo hμg Γ σ sM (x + invVertex Γ))
      hα_cont.continuousOn (fun x hx ↦ (hδ (mem_ball.mp hx)).le)
      (γ := fun ξ ↦ γ ξ - invVertex Γ) (fun _ ↦ mem_univ _)
      (fun ξ ↦ by dsimp only [V]; rw [sub_add_cancel]; exact (hγ.1 ξ).2.sub_const (invVertex Γ))
      (hγ.2.2.sub tendsto_const_nhds)
  have hparam : ∀ ξ : ℝ,
      γ ξ = invState μw μo μg Γ (effSat Γ (γ ξ)) ∧ effSat Γ (γ ξ) ∈ Icc (0 : ℝ) 1 := fun ξ ↦
    ⟨eq_invState_of_invFunctional_eq_zero heff (htrapped ξ),
      effSat_mem_Icc_of_mem_satTriangle Γ (hγ.1 ξ).1⟩
  have hhet : ODE.IsScalarHeteroclinic
      (fun s ↦ reducedFlux (viscRatio μw μo μg Γ) s -
        reducedFlux (viscRatio μw μo μg Γ) sM - σ * (s - sM))
      sM sN (fun ξ ↦ effSat Γ (γ ξ)) := by
    rw [← isViscousProfile_id_invState_iff hμw hμo hμg Γ σ sM sN (fun ξ ↦ (hparam ξ).2),
      isRescaledViscousProfile_iff]
    refine ⟨fun ξ ↦ ?_, ?_, ?_⟩
    · have heq : (fun t ↦ invState μw μo μg Γ (effSat Γ (γ t))) = γ :=
        funext fun t ↦ (hparam t).1.symm
      simpa only [heq, ← (hparam ξ).1] using hγ.1 ξ
    · simpa [fun t ↦ (hparam t).1.symm] using hγ.2.1
    · simpa [fun t ↦ (hparam t).1.symm] using hγ.2.2
  exact ⟨htrapped, hparam, hhet⟩

end ViscousProfileReduction

end Papers.arxiv_2412_04439

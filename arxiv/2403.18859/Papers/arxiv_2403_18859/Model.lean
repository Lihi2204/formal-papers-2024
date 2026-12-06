module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-Level Mixing SIR Model with Local Vaccine Mandates: Next-Generation Matrices and Thresholds

Formalizes Sections 1.2 and 2.1 of Maddalena Donà and Pieter Trapman, *Possible counter-intuitive
impact of local vaccine mandates for vaccine-preventable infectious diseases*
(`arXiv:2403.18859v1`), covering parameter consistency (`\pi \le v`), the unvaccinated
next-generation matrix `A`, the global infection rate calibration
`\lambda_G = R_0^2 / (R_0 + n_c - 1)`, the vaccinated/mandate next-generation matrix `A'(v, \pi)`,
the effective individual reproduction number `R_{0,e}(v, \pi)` as its Perron–Frobenius dominant
eigenvalue, the household reproduction number `R_{*,e}(v, \pi)`, threshold equivalences, and the
critical vaccination coverage `v_{cr}`.

## Main declarations

* `Papers.arxiv_2403_18859.unvaccClassProb`,
  `Papers.arxiv_2403_18859.expectedUnvaccPerClass`,
  `Papers.arxiv_2403_18859.mandate_le_vaccination_of_population_consistency`.
* `Papers.arxiv_2403_18859.lambdaGOfR0`, `Papers.arxiv_2403_18859.nextGenMatrix`,
  `Papers.arxiv_2403_18859.charpoly_nextGenMatrix`,
  `Papers.arxiv_2403_18859.perronRoot_nextGenMatrix_eq`,
  `Papers.arxiv_2403_18859.isDominantEigenvalue_nextGenMatrix`.
* `Papers.arxiv_2403_18859.effectiveNextGenMatrix`, `Papers.arxiv_2403_18859.effectiveR0`,
  `Papers.arxiv_2403_18859.perronRoot_effectiveNextGenMatrix_eq`,
  `Papers.arxiv_2403_18859.isDominantEigenvalue_effectiveNextGenMatrix`.
* `Papers.arxiv_2403_18859.householdR0`, `Papers.arxiv_2403_18859.householdR0_gt_one_iff`,
  `Papers.arxiv_2403_18859.householdR0_gt_one_of_global_gt_one`,
  `Papers.arxiv_2403_18859.householdR0_gt_one_iff_one_sub_mandate_lt`,
  `Papers.arxiv_2403_18859.effectiveR0_gt_one_iff_householdR0_gt_one`,
  `Papers.arxiv_2403_18859.criticalVaccination`,
  `Papers.arxiv_2403_18859.householdR0_le_one_iff_ge_criticalVaccination`.

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Subsection 2.1 (`Model`, lines 76–110) and Section 2
  (`Analysis`, lines 112–208): Equation (1), Figure 1, and Figure 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18859

open Matrix Polynomial

/-! ### Model parameters and consistency (`Sec:Model`, `Sec:Analysis`) -/

/-- Population consistency (`Paper.tex:109, 143`): in a population of `N = m_c * n_c > 0`
children partitioned into `m_c` classes of size `n_c`, if a fraction `v` of all children are
vaccinated and a fraction `π` of classes enforce a vaccine mandate (so at most
`m_c * n_c * (1 - π)` children can remain unvaccinated), then `π ≤ v`. -/
theorem mandate_le_vaccination_of_population_consistency {m_c n_c : ℕ} (hm : 0 < m_c)
    (hn : 0 < n_c) {v pi : ℝ}
    (hcap : (m_c : ℝ) * (n_c : ℝ) * (1 - v) ≤ (m_c : ℝ) * (n_c : ℝ) * (1 - pi)) :
    pi ≤ v := by
  have hN : (0 : ℝ) < (m_c : ℝ) * (n_c : ℝ) := by positivity
  have h1 : 1 - v ≤ 1 - pi := le_of_mul_le_mul_left hcap hN
  linarith

/-- Unvaccinated probability `u := (1 - v) / (1 - π)` inside a class without a vaccine mandate
(`Paper.tex:161`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def unvaccClassProb (v pi : ℝ) : ℝ :=
  (1 - v) / (1 - pi)

theorem unvaccClassProb_def (v pi : ℝ) :
    unvaccClassProb v pi = (1 - v) / (1 - pi) := rfl

@[simp]
theorem unvaccClassProb_zero_right (v : ℝ) :
    unvaccClassProb v 0 = 1 - v := by
  simp [unvaccClassProb]

@[simp]
theorem unvaccClassProb_self {v : ℝ} (hv : v < 1) :
    unvaccClassProb v v = 1 := by
  have hne : 1 - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
  simp [unvaccClassProb, hne]

theorem unvaccClassProb_pos {v pi : ℝ} (hv : v < 1) (hpi : pi < 1) :
    0 < unvaccClassProb v pi :=
  div_pos (sub_pos.mpr hv) (sub_pos.mpr hpi)

theorem unvaccClassProb_le_one {v pi : ℝ} (hpi : pi < 1) (hpiv : pi ≤ v) :
    unvaccClassProb v pi ≤ 1 := by
  rw [unvaccClassProb, div_le_one (sub_pos.mpr hpi)]
  linarith

theorem unvaccClassProb_strictMono_pi {v pi₁ pi₂ : ℝ} (hv : v < 1) (hpi₂ : pi₂ < 1)
    (hlt : pi₁ < pi₂) :
    unvaccClassProb v pi₁ < unvaccClassProb v pi₂ := by
  unfold unvaccClassProb
  exact div_lt_div_of_pos_left (sub_pos.mpr hv) (sub_pos.mpr hpi₂) (by linarith)

/-- Expected number `μ_c = n_c * u(v, π)` of unvaccinated children in a class without a mandate
(`Paper.tex:162`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def expectedUnvaccPerClass (n_c : ℕ) (v pi : ℝ) : ℝ :=
  (n_c : ℝ) * unvaccClassProb v pi

theorem expectedUnvaccPerClass_def (n_c : ℕ) (v pi : ℝ) :
    expectedUnvaccPerClass n_c v pi = (n_c : ℝ) * unvaccClassProb v pi := rfl

/-! ### Next-generation matrices and calibration of `λ_G` (`Eq. matrix`, `Eq. R0form`) -/

/-- Global infection rate `λ_G = R_0^2 / (R_0 + n_c - 1)` calibrated from the basic reproduction
number `R_0` and class size `n_c` when `p_L = 1` (`Paper.tex:131`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaGOfR0 (n_c : ℕ) (R_0 : ℝ) : ℝ :=
  R_0 ^ 2 / (R_0 + ((n_c : ℝ) - 1))

theorem lambdaGOfR0_def (n_c : ℕ) (R_0 : ℝ) :
    lambdaGOfR0 n_c R_0 = R_0 ^ 2 / (R_0 + ((n_c : ℝ) - 1)) := rfl

theorem lambdaGOfR0_pos {n_c : ℕ} (hn : 1 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    0 < lambdaGOfR0 n_c R_0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hden : 0 < R_0 + ((n_c : ℝ) - 1) := by linarith
  exact div_pos (sq_pos_of_pos hR) hden

theorem lambdaGOfR0_lt_R0 {n_c : ℕ} (hn : 2 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    lambdaGOfR0 n_c R_0 < R_0 := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have hden : 0 < R_0 + ((n_c : ℝ) - 1) := by linarith
  rw [lambdaGOfR0, div_lt_iff₀ hden]
  nlinarith

/-- Next-generation matrix `A` for primary (index `0`) and secondary (index `1`) cases in the
absence of vaccination (`v = π = 0`, `Paper.tex:118`). -/
@[expose, nolint defsWithUnderscore]
def nextGenMatrix (n_c : ℕ) (lamG : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lamG, (n_c : ℝ) - 1; lamG, 0]

@[simp]
theorem nextGenMatrix_zero_zero (n_c : ℕ) (lamG : ℝ) :
    nextGenMatrix n_c lamG 0 0 = lamG := rfl

@[simp]
theorem nextGenMatrix_zero_one (n_c : ℕ) (lamG : ℝ) :
    nextGenMatrix n_c lamG 0 1 = (n_c : ℝ) - 1 := rfl

@[simp]
theorem nextGenMatrix_one_zero (n_c : ℕ) (lamG : ℝ) :
    nextGenMatrix n_c lamG 1 0 = lamG := rfl

@[simp]
theorem nextGenMatrix_one_one (n_c : ℕ) (lamG : ℝ) :
    nextGenMatrix n_c lamG 1 1 = 0 := rfl

/-- Characteristic polynomial of `nextGenMatrix n_c lamG` (`Paper.tex:127`):
`X^2 - λ_G X - λ_G (n_c - 1)`. -/
theorem charpoly_nextGenMatrix (n_c : ℕ) (lamG : ℝ) :
    (nextGenMatrix n_c lamG).charpoly =
      X ^ 2 - C lamG * X - C (lamG * ((n_c : ℝ) - 1)) := by
  rw [charpoly_fin_two]
  simp [nextGenMatrix, Matrix.trace, Matrix.det_fin_two]
  ring

/-- `R_0` satisfies the characteristic equation `- (λ_G - R_0) R_0 - λ_G (n_c - 1) = 0` iff
`λ_G = R_0^2 / (R_0 + n_c - 1)` (`Paper.tex:127–131`). -/
theorem charpoly_nextGenMatrix_eval_eq_zero_iff {n_c : ℕ} (hn : 1 ≤ n_c) {R_0 : ℝ}
    (hR : 0 < R_0) (lamG : ℝ) :
    (nextGenMatrix n_c lamG).charpoly.eval R_0 = 0 ↔ lamG = lambdaGOfR0 n_c R_0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hden : R_0 + ((n_c : ℝ) - 1) ≠ 0 := by linarith
  rw [charpoly_nextGenMatrix, lambdaGOfR0]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  constructor
  · intro h
    rw [eq_div_iff hden]
    linarith
  · intro h
    rw [h]
    field_simp [hden]
    ring

private theorem isIrreducible_fin_two_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (!![a, b; c, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos]
  · intro i j
    refine ⟨2, by decide, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [le_of_lt ha, le_of_lt hb, le_of_lt hc]

/-- For `n_c ≥ 2` and `R_0 > 0`, the Perron root of `nextGenMatrix n_c (lambdaGOfR0 n_c R_0)`
equals `R_0` (`Paper.tex:115, 140`). -/
theorem perronRoot_nextGenMatrix_eq {n_c : ℕ} (hn : 2 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    (nextGenMatrix n_c (lambdaGOfR0 n_c R_0)).perronRoot = R_0 := by
  have hn1 : 1 ≤ n_c := by omega
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have hlam : 0 < lambdaGOfR0 n_c R_0 := lambdaGOfR0_pos hn1 hR
  have hirr : (nextGenMatrix n_c (lambdaGOfR0 n_c R_0)).IsIrreducible := by
    simpa [nextGenMatrix] using isIrreducible_fin_two_of_pos hlam (by linarith) hlam
  let u : Fin 2 → ℝ := ![R_0, lambdaGOfR0 n_c R_0]
  have hu : ∀ i, 0 < u i := by
    intro i
    fin_cases i <;> simp [u, hR, hlam]
  have hAu : nextGenMatrix n_c (lambdaGOfR0 n_c R_0) *ᵥ u = R_0 • u := by
    ext i
    fin_cases i
    · have hchar := (charpoly_nextGenMatrix_eval_eq_zero_iff hn1 hR (lambdaGOfR0 n_c R_0)).mpr rfl
      rw [charpoly_nextGenMatrix] at hchar
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hchar
      simp only [nextGenMatrix, u, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp [nextGenMatrix, u, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (le_of_lt hR) hu hAu

/-- `R_0` is the dominant eigenvalue (`R_I = R_0`) of `nextGenMatrix n_c (lambdaGOfR0 n_c R_0)`
(`Paper.tex:115, 140`). -/
theorem isDominantEigenvalue_nextGenMatrix {n_c : ℕ} (hn : 2 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    (nextGenMatrix n_c (lambdaGOfR0 n_c R_0)).IsDominantEigenvalue R_0 := by
  have hn1 : 1 ≤ n_c := by omega
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have hlam : 0 < lambdaGOfR0 n_c R_0 := lambdaGOfR0_pos hn1 hR
  have hirr : (nextGenMatrix n_c (lambdaGOfR0 n_c R_0)).IsIrreducible := by
    simpa [nextGenMatrix] using isIrreducible_fin_two_of_pos hlam (by linarith) hlam
  have hroot : (nextGenMatrix n_c (lambdaGOfR0 n_c R_0)).perronRoot = R_0 :=
    perronRoot_nextGenMatrix_eq hn hR
  convert hirr.perronFrobenius_real.2.1 using 1
  exact hroot.symm

/-- Baseline numerical calibration (`Paper.tex:134`): for `R_0 = 15` and `n_c = 25`,
`λ_G = 225 / 39 = 75 / 13` (`≈ 5.8`). -/
theorem lambdaGOfR0_measles_baseline :
    lambdaGOfR0 25 15 = 75 / 13 := by
  norm_num [lambdaGOfR0]

/-! ### Effective next-generation matrix `A'(v, π)` and `R_{0,e}(v, π)` (`Paper.tex:145–158`) -/

/-- Effective next-generation matrix `A'(v, π)` after vaccination `v` and mandate fraction `π`
(`Paper.tex:147`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def effectiveNextGenMatrix (n_c : ℕ) (lamG v pi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lamG * (1 - v), ((n_c : ℝ) - 1) * unvaccClassProb v pi; lamG * (1 - v), 0]

/-- Effective individual reproduction number `R_{0,e}(v, π)`, the positive root of the
characteristic polynomial of `A'(v, π)` (`Paper.tex:145–158`, `Fig. B`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def effectiveR0 (n_c : ℕ) (lamG v pi : ℝ) : ℝ :=
  (lamG * (1 - v) +
    Real.sqrt ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi))) / 2

theorem effectiveR0_def (n_c : ℕ) (lamG v pi : ℝ) :
    effectiveR0 n_c lamG v pi =
      (lamG * (1 - v) +
        Real.sqrt ((lamG * (1 - v)) ^ 2 +
          4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi))) / 2 := rfl

theorem charpoly_effectiveNextGenMatrix (n_c : ℕ) (lamG v pi : ℝ) :
    (effectiveNextGenMatrix n_c lamG v pi).charpoly =
      X ^ 2 - C (lamG * (1 - v)) * X -
        C (lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi)) := by
  rw [charpoly_fin_two]
  simp [effectiveNextGenMatrix, Matrix.trace, Matrix.det_fin_two]
  ring

theorem charpoly_effectiveNextGenMatrix_eval_effectiveR0 {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ}
    (hlam : 0 ≤ lamG) {v pi : ℝ} (hv : v < 1) (hpi : pi < 1) :
    (effectiveNextGenMatrix n_c lamG v pi).charpoly.eval (effectiveR0 n_c lamG v pi) = 0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hu : 0 < unvaccClassProb v pi := unvaccClassProb_pos hv hpi
  have hdisc : 0 ≤ (lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi) := by
    have h1 : 0 ≤ (n_c : ℝ) - 1 := by linarith
    have h2 : 0 ≤ 1 - v := by linarith
    positivity
  rw [charpoly_effectiveNextGenMatrix, effectiveR0]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  have hsq : Real.sqrt ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi)) ^ 2 =
      (lamG * (1 - v)) ^ 2 +
        4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi) :=
    Real.sq_sqrt hdisc
  linarith [show (((lamG * (1 - v) + Real.sqrt ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi))) / 2) ^ 2 -
      lamG * (1 - v) * ((lamG * (1 - v) + Real.sqrt ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi))) / 2) -
      lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi)) =
      (Real.sqrt ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi)) ^ 2 -
      ((lamG * (1 - v)) ^ 2 +
      4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi))) / 4 by ring]

/-- `effectiveR0` equals the Perron root of `effectiveNextGenMatrix` (`Paper.tex:145`). -/
theorem perronRoot_effectiveNextGenMatrix_eq {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {v pi : ℝ} (hv : v < 1) (hpi : pi < 1) :
    (effectiveNextGenMatrix n_c lamG v pi).perronRoot = effectiveR0 n_c lamG v pi := by
  have hn1 : 1 ≤ n_c := by omega
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have ha : 0 < lamG * (1 - v) := mul_pos hlam (sub_pos.mpr hv)
  have hb : 0 < ((n_c : ℝ) - 1) * unvaccClassProb v pi :=
    mul_pos (by linarith) (unvaccClassProb_pos hv hpi)
  have hirr : (effectiveNextGenMatrix n_c lamG v pi).IsIrreducible := by
    simpa [effectiveNextGenMatrix] using isIrreducible_fin_two_of_pos ha hb ha
  have hRpos : 0 < effectiveR0 n_c lamG v pi := by
    rw [effectiveR0]
    have hsq : 0 ≤ Real.sqrt ((lamG * (1 - v)) ^ 2 +
        4 * lamG * (1 - v) * (((n_c : ℝ) - 1) * unvaccClassProb v pi)) := Real.sqrt_nonneg _
    linarith
  let u : Fin 2 → ℝ := ![effectiveR0 n_c lamG v pi, lamG * (1 - v)]
  have hu : ∀ i, 0 < u i := by
    intro i
    fin_cases i <;> simp [u, hRpos, ha]
  have hAu : effectiveNextGenMatrix n_c lamG v pi *ᵥ u = effectiveR0 n_c lamG v pi • u := by
    ext i
    fin_cases i
    · have hchar := charpoly_effectiveNextGenMatrix_eval_effectiveR0 hn1 (le_of_lt hlam) hv hpi
      rw [charpoly_effectiveNextGenMatrix] at hchar
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hchar
      simp only [effectiveNextGenMatrix, u, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp [effectiveNextGenMatrix, u, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (le_of_lt hRpos) hu hAu

/-- `effectiveR0` is the dominant eigenvalue of `effectiveNextGenMatrix` (`Paper.tex:145`). -/
theorem isDominantEigenvalue_effectiveNextGenMatrix {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {v pi : ℝ} (hv : v < 1) (hpi : pi < 1) :
    (effectiveNextGenMatrix n_c lamG v pi).IsDominantEigenvalue (effectiveR0 n_c lamG v pi) := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have ha : 0 < lamG * (1 - v) := mul_pos hlam (sub_pos.mpr hv)
  have hb : 0 < ((n_c : ℝ) - 1) * unvaccClassProb v pi :=
    mul_pos (by linarith) (unvaccClassProb_pos hv hpi)
  have hirr : (effectiveNextGenMatrix n_c lamG v pi).IsIrreducible := by
    simpa [effectiveNextGenMatrix] using isIrreducible_fin_two_of_pos ha hb ha
  have hroot : (effectiveNextGenMatrix n_c lamG v pi).perronRoot = effectiveR0 n_c lamG v pi :=
    perronRoot_effectiveNextGenMatrix_eq hn hlam hv hpi
  convert hirr.perronFrobenius_real.2.1 using 1
  exact hroot.symm

/-- At `v = 0` and `π = 0`, `effectiveR0` recovers `R_0` when `λ_G = R_0^2 / (R_0 + n_c - 1)`. -/
theorem effectiveR0_zero_zero_of_lambdaGOfR0 {n_c : ℕ} (hn : 2 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    effectiveR0 n_c (lambdaGOfR0 n_c R_0) 0 0 = R_0 := by
  rw [← perronRoot_effectiveNextGenMatrix_eq hn (lambdaGOfR0_pos (by omega) hR) zero_lt_one
    zero_lt_one]
  have hmat : effectiveNextGenMatrix n_c (lambdaGOfR0 n_c R_0) 0 0 =
      nextGenMatrix n_c (lambdaGOfR0 n_c R_0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [effectiveNextGenMatrix, nextGenMatrix]
  rw [hmat, perronRoot_nextGenMatrix_eq hn hR]

/-! ### Household reproduction number `R_{*,e}(v, π)` and critical coverage (`Eq. R*`) -/

/-- Household reproduction number `R_{*,e}(v, π) = [1 + (n_c - 1) u(v, π)] (1 - v) λ_G`
(`Paper.tex:182`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def householdR0 (n_c : ℕ) (lamG v pi : ℝ) : ℝ :=
  (1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi) * (1 - v) * lamG

theorem householdR0_def (n_c : ℕ) (lamG v pi : ℝ) :
    householdR0 n_c lamG v pi =
      (1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi) * (1 - v) * lamG := rfl

theorem householdR0_nonneg {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ} (hlam : 0 ≤ lamG) {v pi : ℝ}
    (hv : v ≤ 1) (hpi : pi < 1) :
    0 ≤ householdR0 n_c lamG v pi := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hu : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  rw [householdR0]
  have h1 : 0 ≤ 1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi := by nlinarith
  have h2 : 0 ≤ 1 - v := sub_nonneg.mpr hv
  positivity

theorem householdR0_pos {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG) {v pi : ℝ}
    (hv : v < 1) (hpi : pi < 1) :
    0 < householdR0 n_c lamG v pi := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hu : 0 < unvaccClassProb v pi := unvaccClassProb_pos hv hpi
  rw [householdR0]
  have h1 : 0 < 1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi := by nlinarith
  have h2 : 0 < 1 - v := sub_pos.mpr hv
  positivity

/-- For `n_c ≥ 2`, `λ_G > 0`, and `v < 1`, `R_{*,e}(v, π)` is strictly increasing in the
mandate fraction `π ∈ [0, v]` (`Paper.tex:193, 206`, `Fig. 1` right). -/
theorem householdR0_strictMono_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {v pi₁ pi₂ : ℝ} (hv : v < 1) (hpi₂ : pi₂ < 1) (hlt : pi₁ < pi₂) :
    householdR0 n_c lamG v pi₁ < householdR0 n_c lamG v pi₂ := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n_c : ℝ) - 1 := by linarith
  have hu := unvaccClassProb_strictMono_pi hv hpi₂ hlt
  rw [householdR0, householdR0]
  have h1 : 1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi₁ <
      1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi₂ := by nlinarith
  have h2 : (1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi₁) * (1 - v) <
      (1 + ((n_c : ℝ) - 1) * unvaccClassProb v pi₂) * (1 - v) :=
    mul_lt_mul_of_pos_right h1 (sub_pos.mpr hv)
  exact mul_lt_mul_of_pos_right h2 hlam

/-- For `n_c ≥ 1`, `λ_G > 0`, and `π < 1`, `R_{*,e}(v, π)` is strictly decreasing in the
vaccination fraction `v ∈ [π, 1]` (`Paper.tex:206`, `Fig. 1` left). -/
theorem householdR0_strictAnti_v {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {pi v₁ v₂ : ℝ} (hpi : pi < 1) (hv₂ : v₂ ≤ 1) (hlt : v₁ < v₂) :
    householdR0 n_c lamG v₂ pi < householdR0 n_c lamG v₁ pi := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have h1pi : 0 < 1 - pi := sub_pos.mpr hpi
  have hu_lt : unvaccClassProb v₂ pi < unvaccClassProb v₁ pi := by
    unfold unvaccClassProb
    exact div_lt_div_of_pos_right (by linarith) h1pi
  have hu_nonneg : 0 ≤ unvaccClassProb v₂ pi :=
    div_nonneg (sub_nonneg.mpr hv₂) (le_of_lt h1pi)
  have h1v₂ : 0 ≤ 1 - v₂ := sub_nonneg.mpr hv₂
  have hv_lt : 1 - v₂ < 1 - v₁ := by linarith
  rw [householdR0, householdR0]
  have hA_le : 1 + ((n_c : ℝ) - 1) * unvaccClassProb v₂ pi ≤
      1 + ((n_c : ℝ) - 1) * unvaccClassProb v₁ pi := by nlinarith
  have hA_pos : 0 < 1 + ((n_c : ℝ) - 1) * unvaccClassProb v₁ pi := by nlinarith
  have h1 : (1 + ((n_c : ℝ) - 1) * unvaccClassProb v₂ pi) * (1 - v₂) <
      (1 + ((n_c : ℝ) - 1) * unvaccClassProb v₁ pi) * (1 - v₁) := by nlinarith
  exact mul_lt_mul_of_pos_right h1 hlam

/-- Supercriticality equivalence (`Paper.tex:186`):
`R_{*,e}(v, π) > 1 ↔ (1 - v)^2 / (1 - π) * λ_G * (n_c - 1) > 1 - (1 - v) * λ_G`. -/
theorem householdR0_gt_one_iff (n_c : ℕ) (lamG v pi : ℝ) :
    1 < householdR0 n_c lamG v pi ↔
      1 - (1 - v) * lamG < (1 - v) ^ 2 / (1 - pi) * lamG * ((n_c : ℝ) - 1) := by
  rw [householdR0, unvaccClassProb]
  have hid : (1 + ((n_c : ℝ) - 1) * ((1 - v) / (1 - pi))) * (1 - v) * lamG =
      (1 - v) * lamG + (1 - v) ^ 2 / (1 - pi) * lamG * ((n_c : ℝ) - 1) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- If the expected number of global contacts with unvaccinated children exceeds `1`
(`(1 - v) * λ_G > 1`), then `R_{*,e}(v, π) > 1` regardless of `π < 1` (`Paper.tex:188`). -/
theorem householdR0_gt_one_of_global_gt_one {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ}
    (hv : v < 1) (hpi : pi < 1) (hglob : 1 < (1 - v) * lamG) :
    1 < householdR0 n_c lamG v pi := by
  rw [householdR0_gt_one_iff]
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hlam : 0 < lamG := pos_of_mul_pos_right (by linarith) (sub_nonneg.mpr (le_of_lt hv))
  have hpos : 0 ≤ (1 - v) ^ 2 / (1 - pi) * lamG * ((n_c : ℝ) - 1) := by
    have h1 : 0 ≤ (n_c : ℝ) - 1 := by linarith
    have h2 : 0 < 1 - pi := sub_pos.mpr hpi
    positivity
  linarith

/-- When `(1 - v) * λ_G < 1` and `n_c ≥ 2`, `R_{*,e}(v, π) > 1` holds iff the non-mandate school
fraction `1 - π` is strictly below `(1 - v)^2 λ_G (n_c - 1) / (1 - (1 - v) λ_G)`
(`Paper.tex:191`). -/
theorem householdR0_gt_one_iff_one_sub_mandate_lt {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {v pi : ℝ} (hv : v < 1) (hpi : pi < 1) (hglob : (1 - v) * lamG < 1) :
    1 < householdR0 n_c lamG v pi ↔
      1 - pi < (1 - v) ^ 2 * lamG * ((n_c : ℝ) - 1) / (1 - (1 - v) * lamG) := by
  rw [householdR0_gt_one_iff]
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have h1pi : 0 < 1 - pi := sub_pos.mpr hpi
  have hden : 0 < 1 - (1 - v) * lamG := sub_pos.mpr hglob
  have hnum : 0 < (1 - v) ^ 2 * lamG * ((n_c : ℝ) - 1) := by
    have h1 : 0 < 1 - v := sub_pos.mpr hv
    have h2 : 0 < (n_c : ℝ) - 1 := by linarith
    positivity
  rw [lt_div_iff₀ hden]
  have hmul : (1 - v) ^ 2 / (1 - pi) * lamG * ((n_c : ℝ) - 1) =
      (1 - v) ^ 2 * lamG * ((n_c : ℝ) - 1) / (1 - pi) := by ring
  rw [hmul, lt_div_iff₀ h1pi]
  constructor <;> intro h <;> linarith

/-- Individual and household supercriticality coincide: `R_{0,e}(v, π) > 1 ↔ R_{*,e}(v, π) > 1`
(`Paper.tex:184`). -/
theorem effectiveR0_gt_one_iff_householdR0_gt_one {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ}
    (hlam : 0 ≤ lamG) {v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) :
    1 < effectiveR0 n_c lamG v pi ↔ 1 < householdR0 n_c lamG v pi := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hu : 0 ≤ unvaccClassProb v pi := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hpi).le
  set a := lamG * (1 - v)
  set b := ((n_c : ℝ) - 1) * unvaccClassProb v pi
  have ha : 0 ≤ a := mul_nonneg hlam (sub_nonneg.mpr hv)
  have hb : 0 ≤ b := mul_nonneg (by linarith) hu
  have heff : effectiveR0 n_c lamG v pi = (a + Real.sqrt (a ^ 2 + 4 * a * b)) / 2 := by
    dsimp [effectiveR0, a, b]
    ring_nf
  have hhouse : householdR0 n_c lamG v pi = (1 + b) * a := by
    dsimp [householdR0, a, b]
    ring
  rw [heff, hhouse]
  have hdisc : 0 ≤ a ^ 2 + 4 * a * b := by positivity
  constructor
  · intro h
    have hgt : 2 - a < Real.sqrt (a ^ 2 + 4 * a * b) := by linarith
    by_cases ha2 : 2 ≤ a
    · nlinarith
    · push Not at ha2
      have hsq : (2 - a) ^ 2 < Real.sqrt (a ^ 2 + 4 * a * b) ^ 2 := by
        refine sq_lt_sq.mpr ?_
        rw [abs_of_pos (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hgt
      rw [Real.sq_sqrt hdisc] at hsq
      nlinarith
  · intro h
    have hab : 1 < a + a * b := by linarith
    have hsq : (2 - a) ^ 2 < a ^ 2 + 4 * a * b := by nlinarith
    have hrt : 2 - a < Real.sqrt (a ^ 2 + 4 * a * b) := by
      refine (le_abs_self (2 - a)).trans_lt ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

/-- Closed-form critical vaccination coverage `v_{cr}(π)` solving `R_{*,e}(v, π) = 1` for fixed
`π < 1` (`Paper.tex:184`, `Fig. 1`):
`v_{cr}(π) = 1 - (- (1 - π) + √((1 - π)^2 + 4 (1 - π) (n_c - 1) / λ_G)) / (2 (n_c - 1))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def criticalVaccination (n_c : ℕ) (lamG pi : ℝ) : ℝ :=
  1 - (-(1 - pi) + Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG)) /
    (2 * ((n_c : ℝ) - 1))

theorem criticalVaccination_def (n_c : ℕ) (lamG pi : ℝ) :
    criticalVaccination n_c lamG pi =
      1 - (-(1 - pi) + Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG)) /
        (2 * ((n_c : ℝ) - 1)) := rfl

theorem criticalVaccination_lt_one {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {pi : ℝ} (hpi : pi < 1) :
    criticalVaccination n_c lamG pi < 1 := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have h1pi : 0 < 1 - pi := sub_pos.mpr hpi
  have hterm : 0 < 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG := by
    have h1 : 0 < (n_c : ℝ) - 1 := by linarith
    positivity
  have hrt : 1 - pi < Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG) := by
    conv_lhs => rw [← Real.sqrt_sq (le_of_lt h1pi)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [criticalVaccination]
  have hnum : 0 < -(1 - pi) +
      Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG) := by linarith
  have hden : 0 < 2 * ((n_c : ℝ) - 1) := by linarith
  have hdiv : 0 < (-(1 - pi) +
      Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG)) /
      (2 * ((n_c : ℝ) - 1)) := div_pos hnum hden
  linarith

/-- At `v = criticalVaccination n_c lamG pi`, `R_{*,e}(v, π) = 1` (`Paper.tex:184`, `Fig. 1`). -/
theorem householdR0_criticalVaccination {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {pi : ℝ} (hpi : pi < 1) :
    householdR0 n_c lamG (criticalVaccination n_c lamG pi) pi = 1 := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have h1pi : 0 < 1 - pi := sub_pos.mpr hpi
  have hden : (n_c : ℝ) - 1 ≠ 0 := by linarith
  have hdisc : 0 ≤ (1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG := by
    have h1 : 0 < (n_c : ℝ) - 1 := by linarith
    positivity
  set w := (-(1 - pi) + Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG)) /
    (2 * ((n_c : ℝ) - 1))
  have hv : 1 - criticalVaccination n_c lamG pi = w := by simp [criticalVaccination, w]
  have hquad : ((n_c : ℝ) - 1) * w ^ 2 + (1 - pi) * w - (1 - pi) / lamG = 0 := by
    have hsq : Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG) ^ 2 =
        (1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG := Real.sq_sqrt hdisc
    have h1 : ((n_c : ℝ) - 1) * w ^ 2 + (1 - pi) * w - (1 - pi) / lamG =
        (Real.sqrt ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG) ^ 2 -
          ((1 - pi) ^ 2 + 4 * (1 - pi) * ((n_c : ℝ) - 1) / lamG)) /
          (4 * ((n_c : ℝ) - 1)) := by
      dsimp [w]
      field_simp [hden]
      ring
    rw [h1, hsq, sub_self, zero_div]
  have hne1 : 1 - pi ≠ 0 := ne_of_gt h1pi
  have hne2 : lamG ≠ 0 := ne_of_gt hlam
  have hquad' : (((n_c : ℝ) - 1) * w ^ 2 + (1 - pi) * w) * lamG = 1 - pi := by
    have h2 : ((n_c : ℝ) - 1) * w ^ 2 + (1 - pi) * w = (1 - pi) / lamG := by linarith
    rw [h2, div_mul_cancel₀ _ hne2]
  rw [householdR0, unvaccClassProb, hv]
  field_simp [hne1]
  linarith

/-- Monotonicity characterization of `v_{cr}(π)` (`Paper.tex:184`): for any `v ≤ 1` and `π < 1`,
`R_{*,e}(v, π) ≤ 1 ↔ criticalVaccination n_c lamG pi ≤ v`. -/
theorem householdR0_le_one_iff_ge_criticalVaccination {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) :
    householdR0 n_c lamG v pi ≤ 1 ↔ criticalVaccination n_c lamG pi ≤ v := by
  have hn1 : 1 ≤ n_c := by omega
  have hvcr := householdR0_criticalVaccination hn hlam hpi
  have hvcr_lt : criticalVaccination n_c lamG pi < 1 := criticalVaccination_lt_one hn hlam hpi
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hgt := householdR0_strictAnti_v hn1 hlam hpi (le_of_lt hvcr_lt) hlt
    linarith
  · intro hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_of_eq hvcr
    · exact le_of_lt ((householdR0_strictAnti_v hn1 hlam hpi hv hlt).trans_eq hvcr)

/-- Strict supercriticality characterization: for `v ≤ 1` and `π < 1`,
`1 < R_{*,e}(v, π) ↔ v < criticalVaccination n_c lamG pi`. -/
theorem householdR0_gt_one_iff_lt_criticalVaccination {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {v pi : ℝ} (hv : v ≤ 1) (hpi : pi < 1) :
    1 < householdR0 n_c lamG v pi ↔ v < criticalVaccination n_c lamG pi := by
  rw [← not_le, householdR0_le_one_iff_ge_criticalVaccination hn hlam hv hpi, not_le]

/-- Introducing local mandates (`0 < π`) strictly increases the critical vaccination coverage
`v_{cr}(0) < v_{cr}(π)` and pushes `R_{*,e}(v_{cr}(0), π) > 1` (`Paper.tex:206`, `Fig. 1` right). -/
theorem criticalVaccination_zero_lt {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {pi : ℝ} (hpi0 : 0 < pi) (hpi1 : pi < 1) :
    criticalVaccination n_c lamG 0 < criticalVaccination n_c lamG pi := by
  have hvcr0 : criticalVaccination n_c lamG 0 < 1 := criticalVaccination_lt_one hn hlam zero_lt_one
  have hgt : 1 < householdR0 n_c lamG (criticalVaccination n_c lamG 0) pi := by
    rw [← householdR0_criticalVaccination hn hlam zero_lt_one]
    exact householdR0_strictMono_pi hn hlam hvcr0 hpi1 hpi0
  exact (householdR0_gt_one_iff_lt_criticalVaccination hn hlam (le_of_lt hvcr0) hpi1).mp hgt

end Papers.arxiv_2403_18859

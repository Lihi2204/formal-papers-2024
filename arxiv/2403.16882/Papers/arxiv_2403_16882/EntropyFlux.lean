module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v2),
   https://arxiv.org/abs/2403.16882v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16882.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivation and Tadmor Entropy Conservation of the High-Enthalpy Numerical Flux

Formalization of Section 3.2 of `arXiv:2403.16882v2` ("Entropy-conservative high-order methods
for high-enthalpy gas flows"), proved under standard Lean axioms.

## Main declarations

- **Jump-average calculus and entropy-variable jumps**: `jump_mul`, `jump_sq`, `jump_div`,
  `logarithmicMean_mul_jump_log`, `jump_log_eq_jump_div_logarithmicMean`,
  `jump_entropyVarsPrim_one`, `jump_entropyVarsPrim_two`, `jump_entropyVarsPrim_three`,
  `jump_entropyVarsPrim_zero`, `jump_entropyVarsPrim_zero_logMean`, `exists_mvt_slope`,
  `exists_temp_star_entropy_jump`, `exists_temp_star_star_energy_jump`,
  `jump_entropyVarsPrim_zero_dividedDiff`.
- **Upper-triangular jump matrix, inverse formula, and uniqueness**: `omegaJumpMatrix`,
  `isUpperTriangular_omegaJumpMatrix`, `det_omegaJumpMatrix`, `isUnit_det_omegaJumpMatrix`,
  `isUnit_omegaJumpMatrix`, `psiJumpVecX`, `psiJumpVecY`, `vecJump_entropyVarsPrim_eq_mulVec`,
  `jump_fluxPotentialXPrim_eq_dotProduct`, `jump_fluxPotentialYPrim_eq_dotProduct`,
  `transpose_omegaJumpMatrix_mulVec_ecFluxXPrim`, `transpose_omegaJumpMatrix_mulVec_ecFluxYPrim`,
  `ecFluxXPrim_eq_vecMul_inv`, `ecFluxYPrim_eq_vecMul_inv`,
  `eq_ecFluxXPrim_of_transpose_mulVec`, `eq_ecFluxYPrim_of_transpose_mulVec`.
- **Symmetry, diagonal reduction, and exact Tadmor entropy conservation**:
  `tadmor_compat_exactECFluxXPrim`, `tadmor_compat_exactECFluxYPrim`, `ecFluxXPrim_comm`,
  `ecFluxYPrim_comm`, `ecFluxXCons_comm`, `ecFluxYCons_comm`, `exactECFluxXPrim_comm`,
  `exactECFluxYPrim_comm`, `exactECFluxXCons_comm`, `exactECFluxYCons_comm`,
  `ecFluxXPrim_self_of_diag_eq`, `ecFluxYPrim_self_of_diag_eq`, `ecFluxXCons_self_of_diag_eq`,
  `ecFluxYCons_self_of_diag_eq`, `isEntropyConservativeFlux_exactECFluxXCons`,
  `isEntropyConservativeFlux_exactECFluxYCons`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v2`):
- Section 3.2 (`\label{eqn:ec-fluxes}`, Eq. (17)
  `ecFluxXPrim_eq_vecMul_inv` / `ecFluxYPrim_eq_vecMul_inv`): jump-average calculus, mean-value
  slopes,
  invertible upper-triangular matrix system, closed-form matrix-inverse solution and uniqueness,
  and exact Tadmor entropy conservation.

## Formalization Notes

None.
-/

public section

open Set NumericalAnalysis.SummationByParts
open scoped Matrix

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Jump-Average Identities and Entropy-Variable Jump Decompositions -/

/-- Product jump identity $\llbracket a b \rrbracket = \{\!\{a\}\!\} \llbracket b \rrbracket +
\{\!\{b\}\!\} \llbracket a \rrbracket$. -/
theorem jump_mul (aL aR bL bR : ℝ) :
    jump (aL * bL) (aR * bR) = arithMean aL aR * jump bL bR + arithMean bL bR * jump aL aR := by
  simp only [jump_apply, arithMean_apply]; ring

/-- Square jump identity $\llbracket a^2 \rrbracket = 2 \{\!\{a\}\!\} \llbracket a \rrbracket$. -/
theorem jump_sq (aL aR : ℝ) :
    jump (aL ^ 2) (aR ^ 2) = 2 * arithMean aL aR * jump aL aR := by
  simp only [jump_apply, arithMean_apply]; ring

/-- Quotient jump identity $\llbracket a / b \rrbracket = -(\{\!\{a\}\!\} /
\{\!\{b\}\!\}_{\mathrm{geo}}^2) \llbracket b \rrbracket + \{\!\{1 / b\}\!\}
\llbracket a \rrbracket$ for positive denominators. -/
theorem jump_div {bL bR : ℝ} (hbL : 0 < bL) (hbR : 0 < bR) (aL aR : ℝ) :
    jump (aL / bL) (aR / bR) = -(arithMean aL aR / geomMean bL bR ^ 2) * jump bL bR +
      arithMean (1 / bL) (1 / bR) * jump aL aR := by
  rw [geomMean_sq hbL.le hbR.le]; simp only [jump_apply, arithMean_apply]
  field_simp [hbL.ne', hbR.ne']; ring

/-- Logarithmic-mean jump identity $\{\!\{a\}\!\}_{\mathrm{log}} \llbracket \log a \rrbracket =
\llbracket a \rrbracket$ for positive states $a_-, a_+ > 0$. -/
theorem logarithmicMean_mul_jump_log {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    Real.logarithmicMean aL aR * jump (Real.log aL) (Real.log aR) = jump aL aR := by
  rw [jump_apply, jump_apply, Real.logarithmicMean_comm]
  exact Real.logarithmicMean_mul_sub_log haR haL

/-- Quotient form $\llbracket \log a \rrbracket = \llbracket a \rrbracket /
\{\!\{a\}\!\}_{\mathrm{log}}$ for positive states $a_-, a_+ > 0$. -/
theorem jump_log_eq_jump_div_logarithmicMean {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    jump (Real.log aL) (Real.log aR) = jump aL aR / Real.logarithmicMean aL aR :=
  (eq_div_iff (Real.logarithmicMean_pos haL haR).ne').mpr
    (by rw [mul_comm]; exact logarithmicMean_mul_jump_log haL haR)

/-- Jump decomposition of $\omega_2 = v_x / T$ in terms of primitive-variable jumps. -/
theorem jump_entropyVarsPrim_one (k m : ℝ) (εInt η : ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 1) (entropyVarsPrim k m εInt η zR 1) =
      -(arithMean (zL 1) (zR 1) / geomMean (zL 3) (zR 3) ^ 2) * jump (zL 3) (zR 3) +
        arithMean (1 / zL 3) (1 / zR 3) * jump (zL 1) (zR 1) := by
  rw [mem_admissiblePrimSet] at hzL hzR
  simp only [entropyVarsPrim_one]; exact jump_div hzL.2 hzR.2 (zL 1) (zR 1)

/-- Jump decomposition of $\omega_3 = v_y / T$ in terms of primitive-variable jumps. -/
theorem jump_entropyVarsPrim_two (k m : ℝ) (εInt η : ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 2) (entropyVarsPrim k m εInt η zR 2) =
      -(arithMean (zL 2) (zR 2) / geomMean (zL 3) (zR 3) ^ 2) * jump (zL 3) (zR 3) +
        arithMean (1 / zL 3) (1 / zR 3) * jump (zL 2) (zR 2) := by
  rw [mem_admissiblePrimSet] at hzL hzR
  simp only [entropyVarsPrim_two]; exact jump_div hzL.2 hzR.2 (zL 2) (zR 2)

/-- Jump decomposition of $\omega_4 = -1 / T$ in terms of the temperature jump. -/
theorem jump_entropyVarsPrim_three (k m : ℝ) (εInt η : ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 3) (entropyVarsPrim k m εInt η zR 3) =
      (1 / geomMean (zL 3) (zR 3) ^ 2) * jump (zL 3) (zR 3) := by
  rw [mem_admissiblePrimSet] at hzL hzR
  simp only [entropyVarsPrim_three, geomMean_sq hzL.2.le hzR.2.le, jump_apply]
  field_simp [hzL.2.ne', hzR.2.ne']; ring

/-- Unconditional jump decomposition of $\omega_1$ retaining $\llbracket \log \rho \rrbracket$,
$\llbracket \eta(T) \rrbracket$, and $\llbracket \varepsilon_{\mathrm{int}}(T) \rrbracket$. -/
theorem jump_entropyVarsPrim_zero (k m : ℝ) (εInt η : ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 0) (entropyVarsPrim k m εInt η zR 0) =
      -jump (η (zL 3)) (η (zR 3)) + (k / m) * jump (Real.log (zL 0)) (Real.log (zR 0)) -
        (arithMean (εInt (zL 3)) (εInt (zR 3)) / geomMean (zL 3) (zR 3) ^ 2) *
          jump (zL 3) (zR 3) +
        arithMean (1 / zL 3) (1 / zR 3) * jump (εInt (zL 3)) (εInt (zR 3)) +
        ((arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) /
          (2 * geomMean (zL 3) (zR 3) ^ 2)) * jump (zL 3) (zR 3) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 1) (zR 1) * jump (zL 1) (zR 1) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 2) (zR 2) * jump (zL 2) (zR 2) := by
  rw [mem_admissiblePrimSet] at hzL hzR
  simp only [entropyVarsPrim_zero, specificEntropy_apply, geomMean_sq hzL.2.le hzR.2.le,
    jump_apply, arithMean_apply]
  field_simp [hzL.2.ne', hzR.2.ne']; ring

/-- Jump decomposition of $\omega_1$ expressing $\llbracket \log \rho \rrbracket$ via the
logarithmic mean $\llbracket \rho \rrbracket / \{\!\{\rho\}\!\}_{\mathrm{log}}$. -/
theorem jump_entropyVarsPrim_zero_logMean (k m : ℝ) (εInt η : ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 0) (entropyVarsPrim k m εInt η zR 0) =
      -jump (η (zL 3)) (η (zR 3)) +
        (k / m) * (jump (zL 0) (zR 0) / Real.logarithmicMean (zL 0) (zR 0)) -
        (arithMean (εInt (zL 3)) (εInt (zR 3)) / geomMean (zL 3) (zR 3) ^ 2) *
          jump (zL 3) (zR 3) +
        arithMean (1 / zL 3) (1 / zR 3) * jump (εInt (zL 3)) (εInt (zR 3)) +
        ((arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) /
          (2 * geomMean (zL 3) (zR 3) ^ 2)) * jump (zL 3) (zR 3) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 1) (zR 1) * jump (zL 1) (zR 1) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 2) (zR 2) * jump (zL 2) (zR 2) := by
  rw [jump_entropyVarsPrim_zero k m εInt η hzL hzR]
  rw [mem_admissiblePrimSet] at hzL hzR
  rw [jump_log_eq_jump_div_logarithmicMean hzL.1 hzR.1]

/-- Symmetric mean-value jump identity on unordered intervals: if $f$ is continuous on the
unordered segment between $T_-$ and $T_+$ with derivative $f'$ on its interior, then
$\llbracket f(T) \rrbracket = \llbracket T \rrbracket f'(T^\ast)$ for some
$T^\ast \in [\min(T_-, T_+), \max(T_-, T_+)]$. -/
theorem exists_mvt_slope {f df : ℝ → ℝ} {TL TR : ℝ}
    (hcont : ContinuousOn f (uIcc TL TR))
    (hderiv : ∀ T ∈ Ioo (min TL TR) (max TL TR), HasDerivAt f (df T) T) :
    ∃ Tstar ∈ Icc (min TL TR) (max TL TR), jump (f TL) (f TR) = jump TL TR * df Tstar := by
  rcases lt_trichotomy TL TR with hlt | rfl | hgt
  · obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope f df hlt
      (by rwa [uIcc_of_le hlt.le] at hcont)
      fun T hT ↦ hderiv T (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    refine ⟨c, by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact Ioo_subset_Icc_self hc, ?_⟩
    have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hval
    rw [jump_apply, jump_apply]; linarith
  · exact ⟨TL, by simp, by simp⟩
  · obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope f df hgt
      (by rwa [uIcc_of_ge hgt.le] at hcont)
      fun T hT ↦ hderiv T (by rwa [min_eq_right hgt.le, max_eq_left hgt.le])
    refine ⟨c, by rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact Ioo_subset_Icc_self hc, ?_⟩
    have hmul := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hval
    rw [jump_apply, jump_apply]; linarith

/-- Mean-value existence of $T^\ast \in [\min(T_-, T_+), \max(T_-, T_+)]$ satisfying
$\llbracket \eta(T) \rrbracket = \llbracket T \rrbracket \cdot c_v(T^\ast) / T^\ast$. -/
theorem exists_temp_star_entropy_jump {η cv : ℝ → ℝ} {TL TR : ℝ}
    (hcont : ContinuousOn η (uIcc TL TR))
    (hderiv : ∀ T ∈ Ioo (min TL TR) (max TL TR), HasDerivAt η (cv T / T) T) :
    ∃ Tstar ∈ Icc (min TL TR) (max TL TR),
      jump (η TL) (η TR) = jump TL TR * (cv Tstar / Tstar) := exists_mvt_slope hcont hderiv

/-- Mean-value existence of $T^{\ast\ast} \in [\min(T_-, T_+), \max(T_-, T_+)]$ satisfying
$\llbracket \varepsilon_{\mathrm{int}}(T) \rrbracket =
\llbracket T \rrbracket \cdot c_v(T^{\ast\ast})$. -/
theorem exists_temp_star_star_energy_jump {εInt cv : ℝ → ℝ} {TL TR : ℝ}
    (hcont : ContinuousOn εInt (uIcc TL TR))
    (hderiv : ∀ T ∈ Ioo (min TL TR) (max TL TR), HasDerivAt εInt (cv T) T) :
    ∃ TstarStar ∈ Icc (min TL TR) (max TL TR),
      jump (εInt TL) (εInt TR) = jump TL TR * cv TstarStar := exists_mvt_slope hcont hderiv

/-- Final divided-difference jump decomposition of $\omega_1$ in terms of the exact slopes
`entropySlope η cv` and `energySlope εInt cv`. -/
theorem jump_entropyVarsPrim_zero_dividedDiff (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    jump (entropyVarsPrim k m εInt η zL 0) (entropyVarsPrim k m εInt η zR 0) =
      -jump (zL 3) (zR 3) * entropySlope η cv (zL 3) (zR 3) +
        (k / m) * (jump (zL 0) (zR 0) / Real.logarithmicMean (zL 0) (zR 0)) -
        (arithMean (εInt (zL 3)) (εInt (zR 3)) / geomMean (zL 3) (zR 3) ^ 2) *
          jump (zL 3) (zR 3) +
        arithMean (1 / zL 3) (1 / zR 3) * energySlope εInt cv (zL 3) (zR 3) *
          jump (zL 3) (zR 3) +
        ((arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) /
          (2 * geomMean (zL 3) (zR 3) ^ 2)) * jump (zL 3) (zR 3) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 1) (zR 1) * jump (zL 1) (zR 1) -
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (zL 2) (zR 2) * jump (zL 2) (zR 2) := by
  rw [jump_entropyVarsPrim_zero_logMean k m εInt η hzL hzR, entropySlope_apply, energySlope_apply,
    ← dividedDiff_mul_jump η (fun T ↦ cv T / T) (zL 3) (zR 3),
    ← dividedDiff_mul_jump εInt cv (zL 3) (zR 3)]; ring

/-! ### 2. Matrix Formulation, Explicit Inverse Solution, and Exact Tadmor Entropy Conservation -/

/-- The $4 \times 4$ matrix $A(\mathbf{z}_-, \mathbf{z}_+)$ satisfying
$\llbracket \bm{\omega} \rrbracket = A(\mathbf{z}_-, \mathbf{z}_+) \llbracket \mathbf{z} \rrbracket$
for slope functions `q1` and `q2`. -/
def omegaJumpMatrix (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let invT := arithMean (1 / zL 3) (1 / zR 3); let tG := geomMean (zL 3) (zR 3) ^ 2
  let a03 := -q1 (zL 3) (zR 3) - arithMean (εInt (zL 3)) (εInt (zR 3)) / tG +
    invT * q2 (zL 3) (zR 3) +
    (arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) / (2 * tG)
  Matrix.of
    ![![(k / m) / Real.logarithmicMean (zL 0) (zR 0), -invT * arithMean (zL 1) (zR 1),
        -invT * arithMean (zL 2) (zR 2), a03],
      ![0, invT, 0, -arithMean (zL 1) (zR 1) / tG],
      ![0, 0, invT, -arithMean (zL 2) (zR 2) / tG], ![0, 0, 0, 1 / tG]]

theorem omegaJumpMatrix_def (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ) :
    omegaJumpMatrix k m εInt q1 q2 = fun zL zR ↦
      let invT := arithMean (1 / zL 3) (1 / zR 3); let tG := geomMean (zL 3) (zR 3) ^ 2
      let a03 := -q1 (zL 3) (zR 3) - arithMean (εInt (zL 3)) (εInt (zR 3)) / tG +
        invT * q2 (zL 3) (zR 3) +
        (arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) / (2 * tG)
      Matrix.of
        ![![(k / m) / Real.logarithmicMean (zL 0) (zR 0), -invT * arithMean (zL 1) (zR 1),
            -invT * arithMean (zL 2) (zR 2), a03],
          ![0, invT, 0, -arithMean (zL 1) (zR 1) / tG],
          ![0, 0, invT, -arithMean (zL 2) (zR 2) / tG], ![0, 0, 0, 1 / tG]] := by rfl

@[simp, grind =] theorem omegaJumpMatrix_apply (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) (i j : Fin 4) :
    omegaJumpMatrix k m εInt q1 q2 zL zR i j =
      (let invT := arithMean (1 / zL 3) (1 / zR 3); let tG := geomMean (zL 3) (zR 3) ^ 2
       let a03 := -q1 (zL 3) (zR 3) - arithMean (εInt (zL 3)) (εInt (zR 3)) / tG +
         invT * q2 (zL 3) (zR 3) +
         (arithMean (zL 1 ^ 2) (zR 1 ^ 2) + arithMean (zL 2 ^ 2) (zR 2 ^ 2)) / (2 * tG)
       ![![(k / m) / Real.logarithmicMean (zL 0) (zR 0), -invT * arithMean (zL 1) (zR 1),
           -invT * arithMean (zL 2) (zR 2), a03],
         ![0, invT, 0, -arithMean (zL 1) (zR 1) / tG],
         ![0, 0, invT, -arithMean (zL 2) (zR 2) / tG], ![0, 0, 0, 1 / tG]]) i j := by rfl

/-- The entropy-jump matrix $A(\mathbf{z}_-, \mathbf{z}_+)$ is upper triangular. -/
theorem isUpperTriangular_omegaJumpMatrix (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) :
    (omegaJumpMatrix k m εInt q1 q2 zL zR).IsUpperTriangular := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Determinant of the upper-triangular matrix $A(\mathbf{z}_-, \mathbf{z}_+)$ as the product
of its four diagonal entries. -/
theorem det_omegaJumpMatrix (k m : ℝ) (εInt : ℝ → ℝ) (q1 q2 : ℝ → ℝ → ℝ)
    (zL zR : Fin 4 → ℝ) :
    (omegaJumpMatrix k m εInt q1 q2 zL zR).det =
      ((k / m) / Real.logarithmicMean (zL 0) (zR 0)) *
        arithMean (1 / zL 3) (1 / zR 3) * arithMean (1 / zL 3) (1 / zR 3) *
        (1 / geomMean (zL 3) (zR 3) ^ 2) := by
  rw [Matrix.det_of_isUpperTriangular
    (isUpperTriangular_omegaJumpMatrix k m εInt q1 q2 zL zR), Fin.prod_univ_four]
  simp only [omegaJumpMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Nonvanishing (unit property) of $\det A(\mathbf{z}_-, \mathbf{z}_+)$ on `admissiblePrimSet`
for nonzero gas constants $k \ne 0$, $m \ne 0$. -/
theorem isUnit_det_omegaJumpMatrix {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    IsUnit (omegaJumpMatrix k m εInt q1 q2 zL zR).det := by
  rw [mem_admissiblePrimSet] at hzL hzR
  have hlog : Real.logarithmicMean (zL 0) (zR 0) ≠ 0 := (Real.logarithmicMean_pos hzL.1 hzR.1).ne'
  have hinvT : arithMean (1 / zL 3) (1 / zR 3) ≠ 0 := by
    rw [arithMean_apply]; have := hzL.2; have := hzR.2; positivity
  have htG : geomMean (zL 3) (zR 3) ≠ 0 := by
    rw [geomMean_apply]; exact (Real.sqrt_pos.mpr (mul_pos hzL.2 hzR.2)).ne'
  rw [isUnit_iff_ne_zero, det_omegaJumpMatrix]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (div_ne_zero hk hm) hlog) hinvT) hinvT)
    (one_div_ne_zero (pow_ne_zero 2 htG))

/-- Invertibility of $A(\mathbf{z}_-, \mathbf{z}_+)$ in $M_4(\mathbb{R})$ on `admissiblePrimSet`
for nonzero gas constants $k \ne 0$, $m \ne 0$. -/
theorem isUnit_omegaJumpMatrix {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    IsUnit (omegaJumpMatrix k m εInt q1 q2 zL zR) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_omegaJumpMatrix hk hm εInt q1 q2 hzL hzR)

/-- Potential jump vector $B_x(\mathbf{z}_-, \mathbf{z}_+)$ satisfying
$\llbracket \psi_x \rrbracket = B_x(\mathbf{z}_-, \mathbf{z}_+) \cdot
\llbracket \mathbf{z} \rrbracket$. -/
def psiJumpVecX (k m : ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(k / m) * arithMean (zL 1) (zR 1), (k / m) * arithMean (zL 0) (zR 0), 0, 0]
theorem psiJumpVecX_def (k m : ℝ) : psiJumpVecX k m = fun zL zR ↦
    ![(k / m) * arithMean (zL 1) (zR 1), (k / m) * arithMean (zL 0) (zR 0), 0, 0] := by rfl
@[simp, grind =] theorem psiJumpVecX_zero (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecX k m zL zR 0 = (k / m) * arithMean (zL 1) (zR 1) := by rfl
@[simp, grind =] theorem psiJumpVecX_one (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecX k m zL zR 1 = (k / m) * arithMean (zL 0) (zR 0) := by rfl
@[simp, grind =] theorem psiJumpVecX_two (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecX k m zL zR 2 = 0 := by rfl
@[simp, grind =] theorem psiJumpVecX_three (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecX k m zL zR 3 = 0 := by rfl

/-- Potential jump vector $B_y(\mathbf{z}_-, \mathbf{z}_+)$ satisfying
$\llbracket \psi_y \rrbracket = B_y(\mathbf{z}_-, \mathbf{z}_+) \cdot
\llbracket \mathbf{z} \rrbracket$. -/
def psiJumpVecY (k m : ℝ) (zL zR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(k / m) * arithMean (zL 2) (zR 2), 0, (k / m) * arithMean (zL 0) (zR 0), 0]
theorem psiJumpVecY_def (k m : ℝ) : psiJumpVecY k m = fun zL zR ↦
    ![(k / m) * arithMean (zL 2) (zR 2), 0, (k / m) * arithMean (zL 0) (zR 0), 0] := by rfl
@[simp, grind =] theorem psiJumpVecY_zero (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecY k m zL zR 0 = (k / m) * arithMean (zL 2) (zR 2) := by rfl
@[simp, grind =] theorem psiJumpVecY_one (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecY k m zL zR 1 = 0 := by rfl
@[simp, grind =] theorem psiJumpVecY_two (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecY k m zL zR 2 = (k / m) * arithMean (zL 0) (zR 0) := by rfl
@[simp, grind =] theorem psiJumpVecY_three (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    psiJumpVecY k m zL zR 3 = 0 := by rfl

/-- Exact matrix representation $\llbracket \bm{\omega} \rrbracket =
A(\mathbf{z}_-, \mathbf{z}_+) \llbracket \mathbf{z} \rrbracket$ on `admissiblePrimSet`. -/
theorem vecJump_entropyVarsPrim_eq_mulVec (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    vecJump (entropyVarsPrim k m εInt η zL) (entropyVarsPrim k m εInt η zR) =
      omegaJumpMatrix k m εInt (entropySlope η cv) (energySlope εInt cv) zL zR *ᵥ
        vecJump zL zR := by
  have h0 := jump_entropyVarsPrim_zero_dividedDiff k m εInt η cv hzL hzR
  have h1 := jump_entropyVarsPrim_one k m εInt η hzL hzR
  have h2 := jump_entropyVarsPrim_two k m εInt η hzL hzR
  have h3 := jump_entropyVarsPrim_three k m εInt η hzL hzR
  simp only [jump_apply] at h0 h1 h2 h3
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    simp only [vecJump_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      omegaJumpMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [h0]; ring
  · rw [h1]; ring
  · rw [h2]; ring
  · rw [h3]; ring

/-- Potential jump factorization $\llbracket \psi_x \rrbracket =
B_x(\mathbf{z}_-, \mathbf{z}_+) \cdot \llbracket \mathbf{z} \rrbracket$. -/
theorem jump_fluxPotentialXPrim_eq_dotProduct (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    jump (fluxPotentialXPrim k m zL) (fluxPotentialXPrim k m zR) =
      psiJumpVecX k m zL zR ⬝ᵥ vecJump zL zR := by
  simp only [dotProduct, Fin.sum_univ_four, psiJumpVecX_zero, psiJumpVecX_one, psiJumpVecX_two,
    psiJumpVecX_three, vecJump_apply, Pi.sub_apply, fluxPotentialXPrim_apply, jump_apply,
    arithMean_apply]; ring

/-- Potential jump factorization $\llbracket \psi_y \rrbracket =
B_y(\mathbf{z}_-, \mathbf{z}_+) \cdot \llbracket \mathbf{z} \rrbracket$. -/
theorem jump_fluxPotentialYPrim_eq_dotProduct (k m : ℝ) (zL zR : Fin 4 → ℝ) :
    jump (fluxPotentialYPrim k m zL) (fluxPotentialYPrim k m zR) =
      psiJumpVecY k m zL zR ⬝ᵥ vecJump zL zR := by
  simp only [dotProduct, Fin.sum_univ_four, psiJumpVecY_zero, psiJumpVecY_one, psiJumpVecY_two,
    psiJumpVecY_three, vecJump_apply, Pi.sub_apply, fluxPotentialYPrim_apply, jump_apply,
    arithMean_apply]; ring

/-- The $x$-direction numerical flux solves $A(\mathbf{z}_-, \mathbf{z}_+)^{\mathrm{T}}
\mathbf{F}^{\mathrm{num},x} = B_x(\mathbf{z}_-, \mathbf{z}_+)$ on `admissiblePrimSet`. -/
theorem transpose_omegaJumpMatrix_mulVec_ecFluxXPrim (k m : ℝ) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    (omegaJumpMatrix k m εInt q1 q2 zL zR)ᵀ *ᵥ ecFluxXPrim k m εInt q1 q2 zL zR =
      psiJumpVecX k m zL zR := by
  rw [mem_admissiblePrimSet] at hzL hzR
  have hlog_ne : Real.logarithmicMean (zL 0) (zR 0) ≠ 0 :=
    (Real.logarithmicMean_pos hzL.1 hzR.1).ne'
  have hinvT_ne : arithMean (1 / zL 3) (1 / zR 3) ≠ 0 := by
    rw [arithMean_apply]; have := hzL.2; have := hzR.2; positivity
  have htGeo_ne : geomMean (zL 3) (zR 3) ≠ 0 := by
    rw [geomMean_apply]; exact (Real.sqrt_pos.mpr (mul_pos hzL.2 hzR.2)).ne'
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
      omegaJumpMatrix_apply, ecFluxXPrim_zero, ecFluxXPrim_one, ecFluxXPrim_two,
      ecFluxXPrim_three, psiJumpVecX_zero, psiJumpVecX_one, psiJumpVecX_two, psiJumpVecX_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field_simp [hlog_ne]; ring
  · rw [pressureAvg_apply]; field_simp [hinvT_ne]; ring
  · ring
  · rw [ecEnergyFlux_apply]; field_simp [htGeo_ne]; ring

/-- The $y$-direction numerical flux solves $A(\mathbf{z}_-, \mathbf{z}_+)^{\mathrm{T}}
\mathbf{F}^{\mathrm{num},y} = B_y(\mathbf{z}_-, \mathbf{z}_+)$ on `admissiblePrimSet`. -/
theorem transpose_omegaJumpMatrix_mulVec_ecFluxYPrim (k m : ℝ) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    (omegaJumpMatrix k m εInt q1 q2 zL zR)ᵀ *ᵥ ecFluxYPrim k m εInt q1 q2 zL zR =
      psiJumpVecY k m zL zR := by
  rw [mem_admissiblePrimSet] at hzL hzR
  have hlog_ne : Real.logarithmicMean (zL 0) (zR 0) ≠ 0 :=
    (Real.logarithmicMean_pos hzL.1 hzR.1).ne'
  have hinvT_ne : arithMean (1 / zL 3) (1 / zR 3) ≠ 0 := by
    rw [arithMean_apply]; have := hzL.2; have := hzR.2; positivity
  have htGeo_ne : geomMean (zL 3) (zR 3) ≠ 0 := by
    rw [geomMean_apply]; exact (Real.sqrt_pos.mpr (mul_pos hzL.2 hzR.2)).ne'
  refine fin4_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
      omegaJumpMatrix_apply, ecFluxYPrim_zero, ecFluxYPrim_one, ecFluxYPrim_two,
      ecFluxYPrim_three, psiJumpVecY_zero, psiJumpVecY_one, psiJumpVecY_two, psiJumpVecY_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field_simp [hlog_ne]; ring
  · ring
  · rw [pressureAvg_apply]; field_simp [hinvT_ne]; ring
  · rw [ecEnergyFlux_apply]; field_simp [htGeo_ne]; ring

private lemma eq_vecMul_inv_of_transpose_mulVec {A : Matrix (Fin 4) (Fin 4) ℝ} {F B : Fin 4 → ℝ}
    (hA : IsUnit A.det) (hF : Aᵀ *ᵥ F = B) : F = Matrix.vecMul B A⁻¹ := by
  have hAT : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc F = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ F := (Matrix.one_mulVec F).symm
    _ = ((Aᵀ)⁻¹ * Aᵀ) *ᵥ F := by rw [Matrix.nonsing_inv_mul Aᵀ hAT]
    _ = (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ F) := (Matrix.mulVec_mulVec F (Aᵀ)⁻¹ Aᵀ).symm
    _ = (A⁻¹)ᵀ *ᵥ B := by rw [Matrix.transpose_nonsing_inv, hF]
    _ = Matrix.vecMul B A⁻¹ := Matrix.mulVec_transpose A⁻¹ B

/-- Closed-form matrix-inverse formula $\mathbf{F}^{\mathrm{num},x} =
(B_x(\mathbf{z}_-, \mathbf{z}_+) A(\mathbf{z}_-, \mathbf{z}_+)^{-1})^{\mathrm{T}}$ on
`admissiblePrimSet` for $k \ne 0$, $m \ne 0$. -/
theorem ecFluxXPrim_eq_vecMul_inv {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    ecFluxXPrim k m εInt q1 q2 zL zR =
      Matrix.vecMul (psiJumpVecX k m zL zR) (omegaJumpMatrix k m εInt q1 q2 zL zR)⁻¹ :=
  eq_vecMul_inv_of_transpose_mulVec (isUnit_det_omegaJumpMatrix hk hm εInt q1 q2 hzL hzR)
    (transpose_omegaJumpMatrix_mulVec_ecFluxXPrim k m εInt q1 q2 hzL hzR)

/-- Closed-form matrix-inverse formula $\mathbf{F}^{\mathrm{num},y} =
(B_y(\mathbf{z}_-, \mathbf{z}_+) A(\mathbf{z}_-, \mathbf{z}_+)^{-1})^{\mathrm{T}}$ on
`admissiblePrimSet` for $k \ne 0$, $m \ne 0$. -/
theorem ecFluxYPrim_eq_vecMul_inv {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    ecFluxYPrim k m εInt q1 q2 zL zR =
      Matrix.vecMul (psiJumpVecY k m zL zR) (omegaJumpMatrix k m εInt q1 q2 zL zR)⁻¹ :=
  eq_vecMul_inv_of_transpose_mulVec (isUnit_det_omegaJumpMatrix hk hm εInt q1 q2 hzL hzR)
    (transpose_omegaJumpMatrix_mulVec_ecFluxYPrim k m εInt q1 q2 hzL hzR)

/-- Uniqueness of the $x$-direction numerical flux solving
$A(\mathbf{z}_-, \mathbf{z}_+)^{\mathrm{T}} \mathbf{F} = B_x(\mathbf{z}_-, \mathbf{z}_+)$ on
`admissiblePrimSet` for $k \ne 0$, $m \ne 0$. -/
theorem eq_ecFluxXPrim_of_transpose_mulVec {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR F : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet)
    (hF : (omegaJumpMatrix k m εInt q1 q2 zL zR)ᵀ *ᵥ F = psiJumpVecX k m zL zR) :
    F = ecFluxXPrim k m εInt q1 q2 zL zR := by
  rw [eq_vecMul_inv_of_transpose_mulVec (isUnit_det_omegaJumpMatrix hk hm εInt q1 q2 hzL hzR) hF,
    ecFluxXPrim_eq_vecMul_inv hk hm εInt q1 q2 hzL hzR]

/-- Uniqueness of the $y$-direction numerical flux solving
$A(\mathbf{z}_-, \mathbf{z}_+)^{\mathrm{T}} \mathbf{F} = B_y(\mathbf{z}_-, \mathbf{z}_+)$ on
`admissiblePrimSet` for $k \ne 0$, $m \ne 0$. -/
theorem eq_ecFluxYPrim_of_transpose_mulVec {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (εInt : ℝ → ℝ)
    (q1 q2 : ℝ → ℝ → ℝ) {zL zR F : Fin 4 → ℝ}
    (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet)
    (hF : (omegaJumpMatrix k m εInt q1 q2 zL zR)ᵀ *ᵥ F = psiJumpVecY k m zL zR) :
    F = ecFluxYPrim k m εInt q1 q2 zL zR := by
  rw [eq_vecMul_inv_of_transpose_mulVec (isUnit_det_omegaJumpMatrix hk hm εInt q1 q2 hzL hzR) hF,
    ecFluxYPrim_eq_vecMul_inv hk hm εInt q1 q2 hzL hzR]

/-- **Exact Tadmor Entropy-Conservation Compatibility ($x$-direction)** in primitive variables. -/
theorem tadmor_compat_exactECFluxXPrim (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    vecJump (entropyVarsPrim k m εInt η zL) (entropyVarsPrim k m εInt η zR) ⬝ᵥ
        exactECFluxXPrim k m εInt η cv zL zR =
      jump (fluxPotentialXPrim k m zL) (fluxPotentialXPrim k m zR) := by
  rw [exactECFluxXPrim_apply, vecJump_entropyVarsPrim_eq_mulVec k m εInt η cv hzL hzR,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_omegaJumpMatrix_mulVec_ecFluxXPrim k m εInt _ _ hzL hzR,
    jump_fluxPotentialXPrim_eq_dotProduct]

/-- **Exact Tadmor Entropy-Conservation Compatibility ($y$-direction)** in primitive variables. -/
theorem tadmor_compat_exactECFluxYPrim (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {zL zR : Fin 4 → ℝ} (hzL : zL ∈ admissiblePrimSet) (hzR : zR ∈ admissiblePrimSet) :
    vecJump (entropyVarsPrim k m εInt η zL) (entropyVarsPrim k m εInt η zR) ⬝ᵥ
        exactECFluxYPrim k m εInt η cv zL zR =
      jump (fluxPotentialYPrim k m zL) (fluxPotentialYPrim k m zR) := by
  rw [exactECFluxYPrim_apply, vecJump_entropyVarsPrim_eq_mulVec k m εInt η cv hzL hzR,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_omegaJumpMatrix_mulVec_ecFluxYPrim k m εInt _ _ hzL hzR,
    jump_fluxPotentialYPrim_eq_dotProduct]

private lemma ecEnergyFlux_comm (fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 : ℝ) :
    ecEnergyFlux fRho fMx fMy vxL vxR vyL vyR eIntL eIntR TL TR s1 s2 =
      ecEnergyFlux fRho fMx fMy vxR vxL vyR vyL eIntR eIntL TR TL s1 s2 := by
  simp only [ecEnergyFlux_apply, geomMean_comm TL TR, arithMean_comm (1 / TL) (1 / TR),
    arithMean_comm eIntL eIntR, arithMean_comm (vxL ^ 2) (vxR ^ 2),
    arithMean_comm (vyL ^ 2) (vyR ^ 2), arithMean_comm vxL vxR, arithMean_comm vyL vyR]

/-- Symmetry of `ecFluxXPrim` whenever `q1` and `q2` are symmetric at `(zL 3, zR 3)`. -/
theorem ecFluxXPrim_comm (k m : ℝ) (εInt : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {zL zR : Fin 4 → ℝ} (hq1 : q1 (zL 3) (zR 3) = q1 (zR 3) (zL 3))
    (hq2 : q2 (zL 3) (zR 3) = q2 (zR 3) (zL 3)) :
    ecFluxXPrim k m εInt q1 q2 zL zR = ecFluxXPrim k m εInt q1 q2 zR zL := by
  refine fin4_ext
    (by simp only [ecFluxXPrim_zero, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1)])
    (by simp only [ecFluxXPrim_one, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1),
      pressureAvg_comm])
    (by simp only [ecFluxXPrim_two, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1),
      arithMean_comm (zL 2)]) ?_
  simp only [ecFluxXPrim_three]
  rw [Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1), arithMean_comm (zL 2),
    pressureAvg_comm, hq1, hq2]; exact ecEnergyFlux_comm ..

/-- Symmetry of `ecFluxYPrim` whenever `q1` and `q2` are symmetric at `(zL 3, zR 3)`. -/
theorem ecFluxYPrim_comm (k m : ℝ) (εInt : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {zL zR : Fin 4 → ℝ} (hq1 : q1 (zL 3) (zR 3) = q1 (zR 3) (zL 3))
    (hq2 : q2 (zL 3) (zR 3) = q2 (zR 3) (zL 3)) :
    ecFluxYPrim k m εInt q1 q2 zL zR = ecFluxYPrim k m εInt q1 q2 zR zL := by
  refine fin4_ext
    (by simp only [ecFluxYPrim_zero, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 2)])
    (by simp only [ecFluxYPrim_one, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1),
      arithMean_comm (zL 2)])
    (by simp only [ecFluxYPrim_two, Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 2),
      pressureAvg_comm]) ?_
  simp only [ecFluxYPrim_three]
  rw [Real.logarithmicMean_comm (zL 0), arithMean_comm (zL 1), arithMean_comm (zL 2),
    pressureAvg_comm, hq1, hq2]; exact ecEnergyFlux_comm ..

/-- Symmetry of `ecFluxXCons` whenever `q1` and `q2` are symmetric at `(TL, TR)`. -/
theorem ecFluxXCons_comm (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {uL uR : Fin 4 → ℝ}
    (hq1 : q1 (tempOfEnergy (consSpecificInternalEnergy uL))
        (tempOfEnergy (consSpecificInternalEnergy uR)) =
      q1 (tempOfEnergy (consSpecificInternalEnergy uR))
        (tempOfEnergy (consSpecificInternalEnergy uL)))
    (hq2 : q2 (tempOfEnergy (consSpecificInternalEnergy uL))
        (tempOfEnergy (consSpecificInternalEnergy uR)) =
      q2 (tempOfEnergy (consSpecificInternalEnergy uR))
        (tempOfEnergy (consSpecificInternalEnergy uL))) :
    ecFluxXCons k m tempOfEnergy q1 q2 uL uR = ecFluxXCons k m tempOfEnergy q1 q2 uR uL := by
  refine fin4_ext
    (by simp only [ecFluxXCons_zero, Real.logarithmicMean_comm (uL 0),
      arithMean_comm (consVelX uL)])
    (by simp only [ecFluxXCons_one, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      pressureAvg_comm])
    (by simp only [ecFluxXCons_two, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      arithMean_comm (consVelY uL)]) ?_
  simp only [ecFluxXCons_three]
  rw [Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
    arithMean_comm (consVelY uL), pressureAvg_comm, hq1, hq2]; exact ecEnergyFlux_comm ..

/-- Symmetry of `ecFluxYCons` whenever `q1` and `q2` are symmetric at `(TL, TR)`. -/
theorem ecFluxYCons_comm (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {uL uR : Fin 4 → ℝ}
    (hq1 : q1 (tempOfEnergy (consSpecificInternalEnergy uL))
        (tempOfEnergy (consSpecificInternalEnergy uR)) =
      q1 (tempOfEnergy (consSpecificInternalEnergy uR))
        (tempOfEnergy (consSpecificInternalEnergy uL)))
    (hq2 : q2 (tempOfEnergy (consSpecificInternalEnergy uL))
        (tempOfEnergy (consSpecificInternalEnergy uR)) =
      q2 (tempOfEnergy (consSpecificInternalEnergy uR))
        (tempOfEnergy (consSpecificInternalEnergy uL))) :
    ecFluxYCons k m tempOfEnergy q1 q2 uL uR = ecFluxYCons k m tempOfEnergy q1 q2 uR uL := by
  refine fin4_ext
    (by simp only [ecFluxYCons_zero, Real.logarithmicMean_comm (uL 0),
      arithMean_comm (consVelY uL)])
    (by simp only [ecFluxYCons_one, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
      arithMean_comm (consVelY uL)])
    (by simp only [ecFluxYCons_two, Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelY uL),
      pressureAvg_comm]) ?_
  simp only [ecFluxYCons_three]
  rw [Real.logarithmicMean_comm (uL 0), arithMean_comm (consVelX uL),
    arithMean_comm (consVelY uL), pressureAvg_comm, hq1, hq2]; exact ecEnergyFlux_comm ..

/-- Unconditional symmetry of `exactECFluxXPrim`. -/
theorem exactECFluxXPrim_comm (k m : ℝ) (εInt η cv : ℝ → ℝ) (zL zR : Fin 4 → ℝ) :
    exactECFluxXPrim k m εInt η cv zL zR = exactECFluxXPrim k m εInt η cv zR zL := by
  rw [exactECFluxXPrim_apply, exactECFluxXPrim_apply]
  exact ecFluxXPrim_comm k m εInt
    (by simp only [entropySlope_apply]; exact dividedDiff_comm ..)
    (by simp only [energySlope_apply]; exact dividedDiff_comm ..)

/-- Unconditional symmetry of `exactECFluxYPrim`. -/
theorem exactECFluxYPrim_comm (k m : ℝ) (εInt η cv : ℝ → ℝ) (zL zR : Fin 4 → ℝ) :
    exactECFluxYPrim k m εInt η cv zL zR = exactECFluxYPrim k m εInt η cv zR zL := by
  rw [exactECFluxYPrim_apply, exactECFluxYPrim_apply]
  exact ecFluxYPrim_comm k m εInt
    (by simp only [entropySlope_apply]; exact dividedDiff_comm ..)
    (by simp only [energySlope_apply]; exact dividedDiff_comm ..)

/-- Unconditional symmetry of `exactECFluxXCons`. -/
theorem exactECFluxXCons_comm (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) (uL uR : Fin 4 → ℝ) :
    exactECFluxXCons k m εInt η cv tempOfEnergy uL uR =
      exactECFluxXCons k m εInt η cv tempOfEnergy uR uL := by
  rw [exactECFluxXCons_apply, exactECFluxXCons_apply]
  exact ecFluxXCons_comm k m tempOfEnergy
    (by simp only [entropySlope_apply]; exact dividedDiff_comm ..)
    (by simp only [energySlope_apply]; exact dividedDiff_comm ..)

/-- Unconditional symmetry of `exactECFluxYCons`. -/
theorem exactECFluxYCons_comm (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ) (uL uR : Fin 4 → ℝ) :
    exactECFluxYCons k m εInt η cv tempOfEnergy uL uR =
      exactECFluxYCons k m εInt η cv tempOfEnergy uR uL := by
  rw [exactECFluxYCons_apply, exactECFluxYCons_apply]
  exact ecFluxYCons_comm k m tempOfEnergy
    (by simp only [entropySlope_apply]; exact dividedDiff_comm ..)
    (by simp only [energySlope_apply]; exact dividedDiff_comm ..)

private lemma fluxPotential_eulerFluxXCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    fluxPotential (eulerFluxXCons k m tempOfEnergy) (shiftedEntropyFluxXCons k m η tempOfEnergy)
      (entropyVarsCons k m η tempOfEnergy) u = fluxPotentialXCons k m u := by
  simp only [fluxPotential_apply, dotProduct, Fin.sum_univ_four, entropyVarsCons_zero,
    entropyVarsCons_one, entropyVarsCons_two, entropyVarsCons_three, eulerFluxXCons_zero,
    eulerFluxXCons_one, eulerFluxXCons_two, eulerFluxXCons_three, shiftedEntropyFluxXCons_apply,
    shiftedMathEntropy_apply, mathEntropy_apply, fluxPotentialXCons_apply, idealGasPressure_apply,
    consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply]
  field_simp [hρ]; ring

private lemma fluxPotential_eulerFluxYCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    fluxPotential (eulerFluxYCons k m tempOfEnergy) (shiftedEntropyFluxYCons k m η tempOfEnergy)
      (entropyVarsCons k m η tempOfEnergy) u = fluxPotentialYCons k m u := by
  simp only [fluxPotential_apply, dotProduct, Fin.sum_univ_four, entropyVarsCons_zero,
    entropyVarsCons_one, entropyVarsCons_two, entropyVarsCons_three, eulerFluxYCons_zero,
    eulerFluxYCons_one, eulerFluxYCons_two, eulerFluxYCons_three, shiftedEntropyFluxYCons_apply,
    shiftedMathEntropy_apply, mathEntropy_apply, fluxPotentialYCons_apply, idealGasPressure_apply,
    consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply]
  field_simp [hρ]; ring

/-- Diagonal reduction of `ecFluxXPrim` on `admissiblePrimSet` whenever
$q_1(T, T) = q_2(T, T) / T$. -/
theorem ecFluxXPrim_self_of_diag_eq (k m : ℝ) (εInt : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet) (hdiag : q1 (z 3) (z 3) = q2 (z 3) (z 3) / z 3) :
    ecFluxXPrim k m εInt q1 q2 z z = eulerFluxXPrim k m εInt z := by
  rw [mem_admissiblePrimSet] at hz
  refine fin4_ext
    (by rw [ecFluxXPrim_zero, eulerFluxXPrim_zero, Real.logarithmicMean_self hz.1.le,
      arithMean_self])
    (by rw [ecFluxXPrim_one, eulerFluxXPrim_one, Real.logarithmicMean_self hz.1.le, arithMean_self,
      pressureAvg_self k m (z 0) hz.2.ne']; ring)
    (by rw [ecFluxXPrim_two, eulerFluxXPrim_two, Real.logarithmicMean_self hz.1.le, arithMean_self,
      arithMean_self]) ?_
  rw [ecFluxXPrim_three, eulerFluxXPrim_three, ecEnergyFlux_apply,
    Real.logarithmicMean_self hz.1.le, arithMean_self, arithMean_self, arithMean_self,
    arithMean_self, arithMean_self, arithMean_self, geomMean_sq hz.2.le hz.2.le,
    pressureAvg_self k m (z 0) hz.2.ne', hdiag, totalEnergyOfPrim_apply]
  field_simp [hz.2.ne']; ring

/-- Diagonal reduction of `ecFluxYPrim` on `admissiblePrimSet` whenever
$q_1(T, T) = q_2(T, T) / T$. -/
theorem ecFluxYPrim_self_of_diag_eq (k m : ℝ) (εInt : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {z : Fin 4 → ℝ} (hz : z ∈ admissiblePrimSet) (hdiag : q1 (z 3) (z 3) = q2 (z 3) (z 3) / z 3) :
    ecFluxYPrim k m εInt q1 q2 z z = eulerFluxYPrim k m εInt z := by
  rw [mem_admissiblePrimSet] at hz
  refine fin4_ext
    (by rw [ecFluxYPrim_zero, eulerFluxYPrim_zero, Real.logarithmicMean_self hz.1.le,
      arithMean_self])
    (by rw [ecFluxYPrim_one, eulerFluxYPrim_one, Real.logarithmicMean_self hz.1.le, arithMean_self,
      arithMean_self]; ring)
    (by rw [ecFluxYPrim_two, eulerFluxYPrim_two, Real.logarithmicMean_self hz.1.le, arithMean_self,
      pressureAvg_self k m (z 0) hz.2.ne']; ring) ?_
  rw [ecFluxYPrim_three, eulerFluxYPrim_three, ecEnergyFlux_apply,
    Real.logarithmicMean_self hz.1.le, arithMean_self, arithMean_self, arithMean_self,
    arithMean_self, arithMean_self, arithMean_self, geomMean_sq hz.2.le hz.2.le,
    pressureAvg_self k m (z 0) hz.2.ne', hdiag, totalEnergyOfPrim_apply]
  field_simp [hz.2.ne']; ring

/-- Diagonal reduction of `ecFluxXCons` for positive density and positive recovered temperature
whenever $q_1(T, T) = q_2(T, T) / T$. -/
theorem ecFluxXCons_self_of_diag_eq (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {u : Fin 4 → ℝ} (hρ : 0 < u 0)
    (hT : 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hdiag : q1 (tempOfEnergy (consSpecificInternalEnergy u))
        (tempOfEnergy (consSpecificInternalEnergy u)) =
      q2 (tempOfEnergy (consSpecificInternalEnergy u))
        (tempOfEnergy (consSpecificInternalEnergy u)) /
        tempOfEnergy (consSpecificInternalEnergy u)) :
    ecFluxXCons k m tempOfEnergy q1 q2 u u = eulerFluxXCons k m tempOfEnergy u := by
  refine fin4_ext
    (by rw [ecFluxXCons_zero, eulerFluxXCons_zero, Real.logarithmicMean_self hρ.le, arithMean_self])
    (by rw [ecFluxXCons_one, eulerFluxXCons_one, Real.logarithmicMean_self hρ.le, arithMean_self,
      pressureAvg_self k m (u 0) hT.ne']; ring)
    (by rw [ecFluxXCons_two, eulerFluxXCons_two, Real.logarithmicMean_self hρ.le, arithMean_self,
      arithMean_self]) ?_
  rw [ecFluxXCons_three, eulerFluxXCons_three, ecEnergyFlux_apply, Real.logarithmicMean_self hρ.le,
    arithMean_self, arithMean_self, arithMean_self, arithMean_self, arithMean_self, arithMean_self,
    geomMean_sq hT.le hT.le, pressureAvg_self k m (u 0) hT.ne', hdiag,
    consSpecificInternalEnergy_apply]
  field_simp [hρ.ne', hT.ne']; ring

/-- Diagonal reduction of `ecFluxYCons` for positive density and positive recovered temperature
whenever $q_1(T, T) = q_2(T, T) / T$. -/
theorem ecFluxYCons_self_of_diag_eq (k m : ℝ) (tempOfEnergy : ℝ → ℝ) {q1 q2 : ℝ → ℝ → ℝ}
    {u : Fin 4 → ℝ} (hρ : 0 < u 0)
    (hT : 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hdiag : q1 (tempOfEnergy (consSpecificInternalEnergy u))
        (tempOfEnergy (consSpecificInternalEnergy u)) =
      q2 (tempOfEnergy (consSpecificInternalEnergy u))
        (tempOfEnergy (consSpecificInternalEnergy u)) /
        tempOfEnergy (consSpecificInternalEnergy u)) :
    ecFluxYCons k m tempOfEnergy q1 q2 u u = eulerFluxYCons k m tempOfEnergy u := by
  refine fin4_ext
    (by rw [ecFluxYCons_zero, eulerFluxYCons_zero, Real.logarithmicMean_self hρ.le, arithMean_self])
    (by rw [ecFluxYCons_one, eulerFluxYCons_one, Real.logarithmicMean_self hρ.le, arithMean_self,
      arithMean_self]; ring)
    (by rw [ecFluxYCons_two, eulerFluxYCons_two, Real.logarithmicMean_self hρ.le, arithMean_self,
      pressureAvg_self k m (u 0) hT.ne']; ring) ?_
  rw [ecFluxYCons_three, eulerFluxYCons_three, ecEnergyFlux_apply, Real.logarithmicMean_self hρ.le,
    arithMean_self, arithMean_self, arithMean_self, arithMean_self, arithMean_self, arithMean_self,
    geomMean_sq hT.le hT.le, pressureAvg_self k m (u 0) hT.ne', hdiag,
    consSpecificInternalEnergy_apply]
  field_simp [hρ.ne', hT.ne']; ring

/-- **Full Tadmor Entropy Conservation ($x$-direction)** in conservative variables on any domain
`Ω` with positive density, positive recovered temperature, and consistent caloric inversion. -/
theorem isEntropyConservativeFlux_exactECFluxXCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) :
    IsEntropyConservativeFlux Ω (eulerFluxXCons k m tempOfEnergy)
      (shiftedEntropyFluxXCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (exactECFluxXCons k m εInt η cv tempOfEnergy) := by
  refine ⟨?_, fun uL _ uR _ ↦ exactECFluxXCons_comm k m εInt η cv tempOfEnergy uL uR, ?_⟩
  · intro u hu; rw [exactECFluxXCons_apply]
    exact ecFluxXCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
      (by simp only [entropySlope_apply, energySlope_apply, dividedDiff_self])
  · intro u hu v hv
    have hzL : consToPrim tempOfEnergy v ∈ admissiblePrimSet := by
      rw [mem_admissiblePrimSet, consToPrim_zero, consToPrim_three]; exact ⟨hρ v hv, hT v hv⟩
    have hzR : consToPrim tempOfEnergy u ∈ admissiblePrimSet := by
      rw [mem_admissiblePrimSet, consToPrim_zero, consToPrim_three]; exact ⟨hρ u hu, hT u hu⟩
    have htad := tadmor_compat_exactECFluxXPrim k m εInt η cv hzL hzR
    rw [exactECFluxXPrim_apply, ecFluxXPrim_consToPrim k m _ _ (hE v hv) (hE u hu),
      entropyVarsPrim_consToPrim k m εInt η tempOfEnergy (hE v hv),
      entropyVarsPrim_consToPrim k m εInt η tempOfEnergy (hE u hu),
      vecJump_apply, jump_apply] at htad
    rw [exactECFluxXCons_comm k m εInt η cv tempOfEnergy u v, exactECFluxXCons_apply, htad,
      fluxPotential_eulerFluxXCons k m η tempOfEnergy (hρ u hu).ne',
      fluxPotential_eulerFluxXCons k m η tempOfEnergy (hρ v hv).ne']
    simp only [fluxPotentialXPrim_apply, fluxPotentialXCons_apply, consToPrim_zero,
      consToPrim_one, consVelX_apply]
    rw [mul_assoc, mul_div_cancel₀ _ (hρ u hu).ne', mul_assoc, mul_div_cancel₀ _ (hρ v hv).ne']

/-- **Full Tadmor Entropy Conservation ($y$-direction)** in conservative variables on any domain
`Ω` with positive density, positive recovered temperature, and consistent caloric inversion. -/
theorem isEntropyConservativeFlux_exactECFluxYCons (k m : ℝ) (εInt η cv tempOfEnergy : ℝ → ℝ)
    {Ω : Set (Fin 4 → ℝ)} (hρ : ∀ u ∈ Ω, 0 < u 0)
    (hT : ∀ u ∈ Ω, 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hE : ∀ u ∈ Ω, εInt (tempOfEnergy (consSpecificInternalEnergy u)) =
      consSpecificInternalEnergy u) :
    IsEntropyConservativeFlux Ω (eulerFluxYCons k m tempOfEnergy)
      (shiftedEntropyFluxYCons k m η tempOfEnergy) (entropyVarsCons k m η tempOfEnergy)
      (exactECFluxYCons k m εInt η cv tempOfEnergy) := by
  refine ⟨?_, fun uL _ uR _ ↦ exactECFluxYCons_comm k m εInt η cv tempOfEnergy uL uR, ?_⟩
  · intro u hu; rw [exactECFluxYCons_apply]
    exact ecFluxYCons_self_of_diag_eq k m tempOfEnergy (hρ u hu) (hT u hu)
      (by simp only [entropySlope_apply, energySlope_apply, dividedDiff_self])
  · intro u hu v hv
    have hzL : consToPrim tempOfEnergy v ∈ admissiblePrimSet := by
      rw [mem_admissiblePrimSet, consToPrim_zero, consToPrim_three]; exact ⟨hρ v hv, hT v hv⟩
    have hzR : consToPrim tempOfEnergy u ∈ admissiblePrimSet := by
      rw [mem_admissiblePrimSet, consToPrim_zero, consToPrim_three]; exact ⟨hρ u hu, hT u hu⟩
    have htad := tadmor_compat_exactECFluxYPrim k m εInt η cv hzL hzR
    rw [exactECFluxYPrim_apply, ecFluxYPrim_consToPrim k m _ _ (hE v hv) (hE u hu),
      entropyVarsPrim_consToPrim k m εInt η tempOfEnergy (hE v hv),
      entropyVarsPrim_consToPrim k m εInt η tempOfEnergy (hE u hu),
      vecJump_apply, jump_apply] at htad
    rw [exactECFluxYCons_comm k m εInt η cv tempOfEnergy u v, exactECFluxYCons_apply, htad,
      fluxPotential_eulerFluxYCons k m η tempOfEnergy (hρ u hu).ne',
      fluxPotential_eulerFluxYCons k m η tempOfEnergy (hρ v hv).ne']
    simp only [fluxPotentialYPrim_apply, fluxPotentialYCons_apply, consToPrim_zero,
      consToPrim_two, consVelY_apply]
    rw [mul_assoc, mul_div_cancel₀ _ (hρ u hu).ne', mul_assoc, mul_div_cancel₀ _ (hρ v hv).ne']

end

end Papers.arxiv_2403_16882

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02182.SourceCharpoly

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.Polynomial.CubicRoots.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Jacobian Pure-Imaginary Spectrum and Section 2 Errata (`arXiv:2405.02182`, Section 2)

Defines the dimensionless cyclotron-plasma parameters `gammaA` (`Γ_a`) and `gammaB` (`Γ_b`),
proves the repaired discriminant factorization `sourceCubic_discr_eq` and global nonnegativity
`sourceCubic_discr_nonneg` for `Z_i Z_e < 0`, combines Vieta's cubic factorization with the
Routh–Hurwitz criterion to prove `sourceCubic_roots_real_nonpos` and the main Section 2 theorem
`sourceJacobian16_eigenvalues_pureImag`, verifies non-vacuity on `stabilityBenchmarkParameters`
and `stabilityBenchmarkState`, and establishes standard-Lean-axiom refutations of the five
printed Section 2 errata.

## Main declarations

* `Papers.arxiv_2405_02182.gammaA`, `Papers.arxiv_2405_02182.gammaB`.
* `Papers.arxiv_2405_02182.sourceCubic_discr_eq`,
  `Papers.arxiv_2405_02182.gamma_poly_nonneg`,
  `Papers.arxiv_2405_02182.gamma_poly_eq_one_iff`,
  `Papers.arxiv_2405_02182.gamma_poly_eq_one_quadratic_iff`,
  `Papers.arxiv_2405_02182.sourceCubic_discr_nonneg`.
* `Papers.arxiv_2405_02182.sourceCubic_roots_real_nonpos`,
  `Papers.arxiv_2405_02182.sourceJacobian16_eigenvalues_pureImag`,
  `Papers.arxiv_2405_02182.stabilityBenchmarkState`,
  `Papers.arxiv_2405_02182.stabilityBenchmarkState_eigenvalues_pureImag`.
* `Papers.arxiv_2405_02182.erratum_line264_missing_imag_unit`,
  `Papers.arxiv_2405_02182.erratum_line297_literalSourceCubic_positive_root`,
  `Papers.arxiv_2405_02182.erratum_line334_literal_discriminant_mismatch`,
  `Papers.arxiv_2405_02182.erratum_line342_literal_gamma_cond_false`,
  `Papers.arxiv_2405_02182.erratum_line354_hurwitz_sign`.

## Source correspondence

* `siam_tf_hdg_paper.tex`, Section 2 (`sec:tf_model`),
  lines 220–241 and 301–358.

## Formalization Notes

* Line 264: omits the imaginary unit `i` on the longitudinal eigenvalue pair.
* Lines 296–298: omits the exponent `2` on `(ω_{p,e}^2 ω_{c,i} + sign(Z_i Z_e) ω_{p,i}^2 ω_{c,e})`.
* Line 334: omits `+ 2 ω_{c,i} ω_{c,e} (ω_{c,i} + ω_{c,e})^2` inside the discriminant factor.
* Line 342: omits the exponent `2` on `(Γ_b - 1)`.
* Line 354: states `"strictly non-negative real component"` instead of strictly negative real part
  for roots of the Hurwitz quadratic.
-/

namespace Papers.arxiv_2405_02182

open Polynomial

public section

noncomputable section

/-! ### Dimensionless Parameters `Γ_a`, `Γ_b` and Discriminant Factorization -/

/-- Dimensionless cyclotron-plasma parameter
`Γ_a = (ω_{p,e}^2 / (ω_{c,i} (ω_{c,i} + ω_{c,e}))) * (c₀ / V_A)^2`. -/
def gammaA (wpe2 wci wce c0VA : ℝ) : ℝ :=
  wpe2 / (wci * (wci + wce)) * c0VA ^ 2

/-- Definitional unfolding of `gammaA`. -/
theorem gammaA_def (wpe2 wci wce c0VA : ℝ) :
    gammaA wpe2 wci wce c0VA = wpe2 / (wci * (wci + wce)) * c0VA ^ 2 := by rfl

/-- Dimensionless cyclotron-plasma parameter
`Γ_b = (ω_{p,i}^2 / (ω_{c,e} (ω_{c,i} + ω_{c,e}))) * (c₀ / V_A)^2`. -/
def gammaB (wpi2 wci wce c0VA : ℝ) : ℝ :=
  wpi2 / (wce * (wci + wce)) * c0VA ^ 2

/-- Definitional unfolding of `gammaB`. -/
theorem gammaB_def (wpi2 wci wce c0VA : ℝ) :
    gammaB wpi2 wci wce c0VA = wpi2 / (wce * (wci + wce)) * c0VA ^ 2 := by rfl

/-- Repaired exact algebraic factorization of the discriminant of `sourceCubic` (`sgn = -1`,
restoring the missing `+ 2 ω_{c,i} ω_{c,e} (ω_{c,i} + ω_{c,e})^2` term of line 334). -/
theorem sourceCubic_discr_eq (wpi2 wpe2 wci wce c0VA : ℝ) (hwci : 0 < wci) (hwce : 0 < wce) :
    let ga := gammaA wpe2 wci wce c0VA
    let gb := gammaB wpi2 wci wce c0VA
    (sourceCubic wpi2 wpe2 wci wce c0VA (-1)).discr =
      (c0VA ^ 2 * (wpi2 * wci - wpe2 * wce) + wci * wce * (wci - wce)) ^ 2 *
        (4 * (wci + wce) ^ 3 *
            (ga * wci ^ 3 * (ga - 1) ^ 2 + gb * wce ^ 3 * (gb - 1) ^ 2) +
          wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2 * ((gb - 1) ^ 2 + (ga - 1) ^ 2) +
          ga * gb * wci * wce *
            (19 * (wci + wce) ^ 4 + 12 * (wci + wce) ^ 3 * (ga * wci + gb * wce) +
              (wci ^ 2 - wce ^ 2) ^ 2 + 2 * wci * wce * (wci + wce) ^ 2) -
          wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2) := by
  dsimp only
  rw [sourceCubic_def, Cubic.discr_mk, gammaA_def, gammaB_def]
  have h1 : wci ≠ 0 := hwci.ne'
  have h2 : wce ≠ 0 := hwce.ne'
  have h12 : wci + wce ≠ 0 := (add_pos hwci hwce).ne'
  field_simp [h1, h2, h12]
  ring

/-- Repaired sufficient inequality (`siam_tf_hdg_paper.tex:342`, restoring `^2` on `Γ_b - 1`):
for all `Γ_a ≥ 0` and `Γ_b ≥ 0`, `Γ_a Γ_b (19 + 12 (Γ_a + Γ_b)) + (Γ_a - 1)^2 + (Γ_b - 1)^2 ≥ 1`. -/
theorem gamma_poly_nonneg (ga gb : ℝ) (hga : 0 ≤ ga) (hgb : 0 ≤ gb) :
    1 ≤ ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 := by
  have hid :
      ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1 =
        (ga + gb - 1) ^ 2 + ga * gb * (17 + 12 * (ga + gb)) := by ring
  have hpos : 0 ≤ (ga + gb - 1) ^ 2 + ga * gb * (17 + 12 * (ga + gb)) := by positivity
  linarith

/-- Characterization of equality in `gamma_poly_nonneg` for `Γ_a ≥ 0`, `Γ_b ≥ 0`: equality
holds if and only if `(Γ_a, Γ_b) = (1, 0)` or `(Γ_a, Γ_b) = (0, 1)`. -/
theorem gamma_poly_eq_one_iff (ga gb : ℝ) (hga : 0 ≤ ga) (hgb : 0 ≤ gb) :
    ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 = 1 ↔
      (ga = 1 ∧ gb = 0) ∨ (ga = 0 ∧ gb = 1) := by
  constructor
  · intro heq
    have hid :
        (ga + gb - 1) ^ 2 + ga * gb * (17 + 12 * (ga + gb)) = 0 := by
      linarith [show ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1 =
        (ga + gb - 1) ^ 2 + ga * gb * (17 + 12 * (ga + gb)) by ring]
    have h1_nn : 0 ≤ (ga + gb - 1) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ ga * gb * (17 + 12 * (ga + gb)) := by positivity
    have hsum1 : ga + gb = 1 := by
      have hsq : (ga + gb - 1) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    have hprod0 : ga * gb * (17 + 12 * (ga + gb)) = 0 := by linarith
    rw [hsum1] at hprod0
    have hgab : ga * gb = 0 := by linarith
    rcases mul_eq_zero.mp hgab with rfl | rfl
    · right; exact ⟨rfl, by linarith⟩
    · left; exact ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Exact quadratic formula (`siam_tf_hdg_paper.tex:346`) solving
`Γ_a Γ_b (19 + 12 (Γ_a + Γ_b)) + (Γ_a - 1)^2 + (Γ_b - 1)^2 = 1` for `Γ_a` in terms of `Γ_b`. -/
theorem gamma_poly_eq_one_quadratic_iff (ga gb : ℝ) (hden : 2 + 24 * gb ≠ 0)
    (hrad : 0 ≤ -116 * gb + 3 * gb ^ 2 * (135 + 8 * gb * (17 + 6 * gb))) :
    ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 = 1 ↔
      let rad := -116 * gb + 3 * gb ^ 2 * (135 + 8 * gb * (17 + 6 * gb))
      ga = (2 - 12 * gb ^ 2 - 19 * gb + Real.sqrt rad) / (2 + 24 * gb) ∨
        ga = (2 - 12 * gb ^ 2 - 19 * gb - Real.sqrt rad) / (2 + 24 * gb) := by
  dsimp only
  set rad := -116 * gb + 3 * gb ^ 2 * (135 + 8 * gb * (17 + 6 * gb))
  set s := Real.sqrt rad
  have hs : s ^ 2 = rad := Real.sq_sqrt hrad
  have hcomp :
      2 * (2 + 24 * gb) *
          (ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1) =
        ((2 + 24 * gb) * ga - (2 - 12 * gb ^ 2 - 19 * gb)) ^ 2 - s ^ 2 := by
    linear_combination hs
  have h2den : (2 * (2 + 24 * gb)) ≠ 0 := mul_ne_zero two_ne_zero hden
  constructor
  · intro heq
    have hdiff : ((2 + 24 * gb) * ga - (2 - 12 * gb ^ 2 - 19 * gb)) ^ 2 = s ^ 2 := by
      have h0 : 2 * (2 + 24 * gb) *
          (ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1) = 0 := by
        rw [sub_eq_zero.mpr heq, mul_zero]
      linarith [hcomp]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff with hpos | hneg
    · left; exact (eq_div_iff hden).mpr (by linarith)
    · right; exact (eq_div_iff hden).mpr (by linarith)
  · intro hroot
    have hdiff : ((2 + 24 * gb) * ga - (2 - 12 * gb ^ 2 - 19 * gb)) ^ 2 - s ^ 2 = 0 := by
      rcases hroot with rfl | rfl <;> · field_simp [hden]; ring
    have hmul0 :
        2 * (2 + 24 * gb) *
          (ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1) = 0 := by
      linarith [hcomp]
    rcases mul_eq_zero.mp hmul0 with hzero | hsub
    · exact absurd hzero h2den
    · exact sub_eq_zero.mp hsub

/-- Nonnegativity of the discriminant of `sourceCubic` (`sgn = -1`) for all nonnegative
frequencies `ω_{p,i}^2, ω_{p,e}^2, ω_{c,i}, ω_{c,e}` and arbitrary `c₀ / V_A : ℝ`. -/
theorem sourceCubic_discr_nonneg {wpi2 wpe2 wci wce : ℝ}
    (hwpi2 : 0 ≤ wpi2) (hwpe2 : 0 ≤ wpe2) (hwci : 0 ≤ wci) (hwce : 0 ≤ wce) (c0VA : ℝ) :
    0 ≤ (sourceCubic wpi2 wpe2 wci wce c0VA (-1)).discr := by
  rcases hwci.eq_or_lt with rfl | hwci_pos
  · rw [sourceCubic_def, Cubic.discr_mk]
    have hid :
        (0 ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) ^ 2 *
            (0 ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * 0 ^ 2) * c0VA ^ 2 +
              (wpi2 + wpe2) ^ 2 * c0VA ^ 4) ^ 2 -
          4 * 1 *
            (0 ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * 0 ^ 2) * c0VA ^ 2 +
              (wpi2 + wpe2) ^ 2 * c0VA ^ 4) ^ 3 -
          4 * (0 ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) ^ 3 *
            ((wpe2 * 0 + -1 * wpi2 * wce) ^ 2 * c0VA ^ 4) -
          27 * 1 ^ 2 * ((wpe2 * 0 + -1 * wpi2 * wce) ^ 2 * c0VA ^ 4) ^ 2 +
          18 * 1 * (0 ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) *
            (0 ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * 0 ^ 2) * c0VA ^ 2 +
              (wpi2 + wpe2) ^ 2 * c0VA ^ 4) *
            ((wpe2 * 0 + -1 * wpi2 * wce) ^ 2 * c0VA ^ 4) =
          c0VA ^ 4 * wce ^ 2 * wpe2 ^ 2 *
            (4 * (c0VA ^ 2 * wpe2) ^ 3 + 12 * (c0VA ^ 2 * wpe2) ^ 2 * (c0VA ^ 2 * wpi2) +
              12 * (c0VA ^ 2 * wpe2) * (c0VA ^ 2 * wpi2) ^ 2 + wce ^ 2 * (c0VA ^ 2 * wpe2) ^ 2 +
              20 * wce ^ 2 * (c0VA ^ 2 * wpe2) * (c0VA ^ 2 * wpi2) +
              4 * (c0VA ^ 2 * wpi2) * (c0VA ^ 2 * wpi2 - wce ^ 2) ^ 2) := by
      ring
    rw [hid]
    positivity
  · rcases hwce.eq_or_lt with rfl | hwce_pos
    · rw [sourceCubic_def, Cubic.discr_mk]
      have hid :
          (wci ^ 2 + 0 ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) ^ 2 *
              (wci ^ 2 * 0 ^ 2 + 2 * (wpi2 * 0 ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
                (wpi2 + wpe2) ^ 2 * c0VA ^ 4) ^ 2 -
            4 * 1 *
              (wci ^ 2 * 0 ^ 2 + 2 * (wpi2 * 0 ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
                (wpi2 + wpe2) ^ 2 * c0VA ^ 4) ^ 3 -
            4 * (wci ^ 2 + 0 ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) ^ 3 *
              ((wpe2 * wci + -1 * wpi2 * 0) ^ 2 * c0VA ^ 4) -
            27 * 1 ^ 2 * ((wpe2 * wci + -1 * wpi2 * 0) ^ 2 * c0VA ^ 4) ^ 2 +
            18 * 1 * (wci ^ 2 + 0 ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) *
              (wci ^ 2 * 0 ^ 2 + 2 * (wpi2 * 0 ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
                (wpi2 + wpe2) ^ 2 * c0VA ^ 4) *
              ((wpe2 * wci + -1 * wpi2 * 0) ^ 2 * c0VA ^ 4) =
            c0VA ^ 4 * wci ^ 2 * wpi2 ^ 2 *
              (4 * (c0VA ^ 2 * wpi2) ^ 3 + 12 * (c0VA ^ 2 * wpi2) ^ 2 * (c0VA ^ 2 * wpe2) +
                12 * (c0VA ^ 2 * wpi2) * (c0VA ^ 2 * wpe2) ^ 2 + wci ^ 2 * (c0VA ^ 2 * wpi2) ^ 2 +
                20 * wci ^ 2 * (c0VA ^ 2 * wpi2) * (c0VA ^ 2 * wpe2) +
                4 * (c0VA ^ 2 * wpe2) * (c0VA ^ 2 * wpe2 - wci ^ 2) ^ 2) := by
        ring
      rw [hid]
      positivity
    · rw [sourceCubic_discr_eq wpi2 wpe2 wci wce c0VA hwci_pos hwce_pos]
      set ga := gammaA wpe2 wci wce c0VA
      set gb := gammaB wpi2 wci wce c0VA
      have hga : 0 ≤ ga := by dsimp [ga]; rw [gammaA_def]; positivity
      have hgb : 0 ≤ gb := by dsimp [gb]; rw [gammaB_def]; positivity
      have hg :
          0 ≤ ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1 :=
        sub_nonneg.mpr (gamma_poly_nonneg ga gb hga hgb)
      have hQ :
          4 * (wci + wce) ^ 3 *
                (ga * wci ^ 3 * (ga - 1) ^ 2 + gb * wce ^ 3 * (gb - 1) ^ 2) +
              wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2 * ((gb - 1) ^ 2 + (ga - 1) ^ 2) +
              ga * gb * wci * wce *
                (19 * (wci + wce) ^ 4 + 12 * (wci + wce) ^ 3 * (ga * wci + gb * wce) +
                  (wci ^ 2 - wce ^ 2) ^ 2 + 2 * wci * wce * (wci + wce) ^ 2) -
              wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2 =
            wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2 *
                (ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) ^ 2 - 1) +
              4 * (wci + wce) ^ 3 *
                (ga * wci ^ 3 * (ga - 1) ^ 2 + gb * wce ^ 3 * (gb - 1) ^ 2) +
              ga * gb * wci * wce *
                (19 * (wci + wce) ^ 2 * (wci ^ 2 + wci * wce + wce ^ 2) +
                  12 * (wci + wce) ^ 2 * (ga * wci ^ 2 + gb * wce ^ 2) +
                  (wci ^ 2 - wce ^ 2) ^ 2 + 2 * wci * wce * (wci + wce) ^ 2) := by
        ring
      rw [hQ]
      exact mul_nonneg (sq_nonneg _) (by positivity)

/-! ### Nonpositive Real Roots and Pure-Imaginary Source Eigenvalue Theorem -/

/-- Every complex root of `sourceCubic` (`sgn = -1`) is real and nonpositive whenever
`0 < ω_{p,i}^2`, `0 < ω_{p,e}^2`, `0 ≤ ω_{c,i}`, `0 ≤ ω_{c,e}`, and `0 < c₀ / V_A`. -/
theorem sourceCubic_roots_real_nonpos {wpi2 wpe2 wci wce c0VA : ℝ}
    (hwpi2 : 0 < wpi2) (hwpe2 : 0 < wpe2) (hwci : 0 ≤ wci) (hwce : 0 ≤ wce) (hc0 : 0 < c0VA)
    {z : ℂ}
    (hz : ((sourceCubic wpi2 wpe2 wci wce c0VA (-1)).toPoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    z.im = 0 ∧ z.re ≤ 0 := by
  set sc := sourceCubic wpi2 wpe2 wci wce c0VA (-1)
  have ha_pos : 0 < sc.a := by dsimp [sc]; rw [sourceCubic_a]; norm_num
  have hdisc : 0 ≤ sc.discr :=
    sourceCubic_discr_nonneg hwpi2.le hwpe2.le hwci hwce c0VA
  have hd0_pos : 0 < sc.deltaZero := by
    dsimp [sc]
    rw [Cubic.deltaZero_def, sourceCubic_a, sourceCubic_b, sourceCubic_c]
    have hd0_eq :
        (wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) ^ 2 -
            3 * 1 * (wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
              (wpi2 + wpe2) ^ 2 * c0VA ^ 4) =
          (wci ^ 2 - wce ^ 2 + (wpi2 - wpe2) * c0VA ^ 2) ^ 2 + wci ^ 2 * wce ^ 2 +
            4 * wpi2 * wpe2 * c0VA ^ 4 + 2 * wpi2 * c0VA ^ 2 * wci ^ 2 +
            2 * wpe2 * c0VA ^ 2 * wce ^ 2 := by
      ring
    rw [hd0_eq]
    have h4 : 0 < 4 * wpi2 * wpe2 * c0VA ^ 4 := by positivity
    linarith [sq_nonneg (wci ^ 2 - wce ^ 2 + (wpi2 - wpe2) * c0VA ^ 2),
      mul_nonneg (sq_nonneg wci) (sq_nonneg wce),
      show 0 ≤ 2 * wpi2 * c0VA ^ 2 * wci ^ 2 by positivity,
      show 0 ≤ 2 * wpe2 * c0VA ^ 2 * wce ^ 2 by positivity]
  have him : z.im = 0 := by
    have hp := Cubic.toPoly_eq_mul_realRoots ha_pos hdisc hd0_pos
    have hm := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hp
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap, sc, sourceCubic_a, map_one, one_mul] at hm
    have hev :
        (z - (sc.realRoot1 : ℂ)) * (z - (sc.realRoot2 : ℂ)) * (z - (sc.realRoot3 : ℂ)) = 0 := by
      have h0 := hz.eq_zero
      rw [hm] at h0
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] using h0
    rcases mul_eq_zero.mp hev with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1, Complex.ofReal_im]
      · rw [sub_eq_zero.mp h2, Complex.ofReal_im]
    · rw [sub_eq_zero.mp h3, Complex.ofReal_im]
  refine ⟨him, ?_⟩
  have hz_eq : z ^ 3 + (sc.b : ℂ) * z ^ 2 + (sc.c : ℂ) * z + (sc.d : ℂ) = 0 := by
    have h0 := hz.eq_zero
    simp only [sc, Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Complex.coe_algebraMap,
      sourceCubic_a, Complex.ofReal_one, one_mul] at h0
    exact h0
  have hb_pos : 0 < sc.b := by
    dsimp [sc]; rw [sourceCubic_b]
    have hpos : 0 < 2 * (wpi2 + wpe2) * c0VA ^ 2 := by positivity
    linarith [sq_nonneg wci, sq_nonneg wce]
  have hc_pos : 0 < sc.c := by
    dsimp [sc]; rw [sourceCubic_c]
    have hpos : 0 < (wpi2 + wpe2) ^ 2 * c0VA ^ 4 := by positivity
    have h1 : 0 ≤ wci ^ 2 * wce ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 := by positivity
    linarith
  have hd_nn : 0 ≤ sc.d := by dsimp [sc]; rw [sourceCubic_d]; positivity
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · rw [← hd0, Complex.ofReal_zero, add_zero] at hz_eq
    have hfac0 : z * (z ^ 2 + (sc.b : ℂ) * z + (sc.c : ℂ)) = 0 := by linear_combination hz_eq
    rcases mul_eq_zero.mp hfac0 with rfl | hquad
    · simp
    · exact ((ODE.forall_re_neg_of_quadratic_iff sc.b sc.c).mpr ⟨hb_pos, hc_pos⟩ z hquad).le
  · have hrouth : sc.d < sc.b * sc.c := by
      have hid :
          sc.b * sc.c - sc.d =
            2 * c0VA ^ 6 * wpe2 ^ 3 + 6 * c0VA ^ 6 * wpe2 ^ 2 * wpi2 +
              6 * c0VA ^ 6 * wpe2 * wpi2 ^ 2 + 2 * c0VA ^ 6 * wpi2 ^ 3 +
              c0VA ^ 4 * wce ^ 2 * wpe2 ^ 2 + 6 * c0VA ^ 4 * wce ^ 2 * wpe2 * wpi2 +
              4 * c0VA ^ 4 * wce ^ 2 * wpi2 ^ 2 + 2 * c0VA ^ 4 * wce * wci * wpe2 * wpi2 +
              4 * c0VA ^ 4 * wci ^ 2 * wpe2 ^ 2 + 6 * c0VA ^ 4 * wci ^ 2 * wpe2 * wpi2 +
              c0VA ^ 4 * wci ^ 2 * wpi2 ^ 2 + 2 * c0VA ^ 2 * wce ^ 4 * wpi2 +
              4 * c0VA ^ 2 * wce ^ 2 * wci ^ 2 * wpe2 + 4 * c0VA ^ 2 * wce ^ 2 * wci ^ 2 * wpi2 +
              2 * c0VA ^ 2 * wci ^ 4 * wpe2 + wce ^ 4 * wci ^ 2 + wce ^ 2 * wci ^ 4 := by
        dsimp [sc]; rw [sourceCubic_b, sourceCubic_c, sourceCubic_d]; ring
      have hlead : 0 < 2 * c0VA ^ 6 * wpe2 ^ 3 := by positivity
      have hrem :
          0 ≤ 6 * c0VA ^ 6 * wpe2 ^ 2 * wpi2 + 6 * c0VA ^ 6 * wpe2 * wpi2 ^ 2 +
            2 * c0VA ^ 6 * wpi2 ^ 3 + c0VA ^ 4 * wce ^ 2 * wpe2 ^ 2 +
            6 * c0VA ^ 4 * wce ^ 2 * wpe2 * wpi2 + 4 * c0VA ^ 4 * wce ^ 2 * wpi2 ^ 2 +
            2 * c0VA ^ 4 * wce * wci * wpe2 * wpi2 + 4 * c0VA ^ 4 * wci ^ 2 * wpe2 ^ 2 +
            6 * c0VA ^ 4 * wci ^ 2 * wpe2 * wpi2 + c0VA ^ 4 * wci ^ 2 * wpi2 ^ 2 +
            2 * c0VA ^ 2 * wce ^ 4 * wpi2 + 4 * c0VA ^ 2 * wce ^ 2 * wci ^ 2 * wpe2 +
            4 * c0VA ^ 2 * wce ^ 2 * wci ^ 2 * wpi2 + 2 * c0VA ^ 2 * wci ^ 4 * wpe2 +
            wce ^ 4 * wci ^ 2 + wce ^ 2 * wci ^ 4 := by
        positivity
      linarith
    exact ((Polynomial.forall_re_neg_of_cubic_iff sc.b sc.c sc.d).mpr
      ⟨hb_pos, hc_pos, hd_pos, hrouth⟩ z hz_eq).le

private lemma re_eq_zero_of_sq_eq_neg_ofReal {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w ^ 2 = -(r : ℂ)) : w.re = 0 := by
  have hre : w.re ^ 2 - w.im ^ 2 = -r := by
    have h := congr_arg Complex.re hw
    simpa [sq, Complex.mul_re] using h
  have him : 2 * w.re * w.im = 0 := by
    have h := congr_arg Complex.im hw
    simp [sq, Complex.mul_im] at h
    linarith
  have hm0 : w.re = 0 ∨ w.im = 0 := by
    rcases mul_eq_zero.mp him with h2 | him0
    · left; linarith
    · right; exact him0
  rcases hm0 with h0 | him0
  · exact h0
  · rw [him0] at hre
    have hsq0 : w.re ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0

/-- **Main Section 2 Theorem (`arXiv:2405.02182`)**: for every physical, opposite-charge parameter
tuple `P` (`P.IsPhysical`, `P.IsQuasiNeutralSign`) and every state `q` with positive species
densities `0 < ρ_i` and `0 < ρ_e`, every complex eigenvalue `λ` of the `16 × 16` source Jacobian
`sourceJacobian16 P q` is purely imaginary (`λ.re = 0`). -/
theorem sourceJacobian16_eigenvalues_pureImag (P : TwoFluidParameters) (hP : P.IsPhysical)
    (hQ : P.IsQuasiNeutralSign) (q : Fin 16 → ℝ)
    (hrhoI : 0 < (idealPlasmaFieldsOfFin16 q).rhoI)
    (hrhoE : 0 < (idealPlasmaFieldsOfFin16 q).rhoE) {lam : ℂ}
    (hlam : ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot lam) :
    lam.re = 0 := by
  rcases (TwoFluidParameters.isPhysical_def P).mp hP with ⟨hmI, hmE, hzI, hzE, hL, hc0⟩
  have hsgn : Real.sign (P.zI * P.zE) = -1 :=
    Real.sign_of_neg ((TwoFluidParameters.isQuasiNeutralSign_def P).mp hQ)
  set s := idealPlasmaFieldsOfFin16 q
  set wpi2 := plasmaFreqSqI P s.rhoI
  set wpe2 := plasmaFreqSqE P s.rhoE
  set wci := cyclotronFreqI P s.B
  set wce := cyclotronFreqE P s.B
  have hwpi2 : 0 < wpi2 := by
    dsimp [wpi2]; rw [plasmaFreqSqI_def, TwoFluidParameters.alphaI_def]
    exact mul_pos hrhoI (sq_pos_of_ne_zero (div_ne_zero hzI hmI.ne'))
  have hwpe2 : 0 < wpe2 := by
    dsimp [wpe2]; rw [plasmaFreqSqE_def, TwoFluidParameters.alphaE_def]
    exact mul_pos hrhoE (sq_pos_of_ne_zero (div_ne_zero hzE hmE.ne'))
  have hwci : 0 ≤ wci := by dsimp [wci]; rw [cyclotronFreqI_def]; positivity
  have hwce : 0 ≤ wce := by dsimp [wce]; rw [cyclotronFreqE_def]; positivity
  rcases (sourceJacobian16_charpoly_factor P hP q lam).mp hlam with rfl | hlong | htrans
  · simp
  · have hr : 0 ≤ omegaPTau P ^ 2 * (wpi2 + wpe2) := by positivity
    exact re_eq_zero_of_sq_eq_neg_ofReal hr (by simpa only [Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_add] using hlong)
  · rw [hsgn] at htrans
    obtain ⟨hzim, hzre⟩ := sourceCubic_roots_real_nonpos hwpi2 hwpe2 hwci hwce hc0 htrans
    set z : ℂ := (lam / (P.invSkinDepth : ℂ)) ^ 2
    have hz_eq : z = -((-z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzim])
    have hwre : (lam / (P.invSkinDepth : ℂ)).re = 0 :=
      re_eq_zero_of_sq_eq_neg_ofReal (neg_nonneg.mpr hzre) hz_eq
    have hLne : (P.invSkinDepth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hmul : lam = (P.invSkinDepth : ℂ) * (lam / (P.invSkinDepth : ℂ)) :=
      (mul_div_cancel₀ lam hLne).symm
    rw [hmul, Complex.re_ofReal_mul, hwre, mul_zero]

/-- Explicit Section 2 equilibrium plasma state (`siam_tf_hdg_paper.tex:220-241`):
`n_i = n_e = 10`, `U_i = U_e = 7.5e-5`, `u = 0`, `E = 0`, `B = (7.5e-2, 5e-5, 0)`. -/
def stabilityBenchmarkState : IdealPlasmaFields ℝ where
  rhoI := 10
  pI := 0
  eI := 7.5e-5
  rhoE := 10 * (1 / 1836)
  pE := 0
  eE := 7.5e-5
  E := 0
  B := ![7.5e-2, 5e-5, 0]

/-- Definitional unfolding of `stabilityBenchmarkState`. -/
theorem stabilityBenchmarkState_def :
    stabilityBenchmarkState =
      { rhoI := 10
        pI := 0
        eI := 7.5e-5
        rhoE := 10 * (1 / 1836)
        pE := 0
        eE := 7.5e-5
        E := 0
        B := ![7.5e-2, 5e-5, 0] } := by rfl

/-- Non-vacuity witness on `stabilityBenchmarkParameters` and `stabilityBenchmarkState`:
strictly positive densities hold, `0` is an eigenvalue, and every eigenvalue of `sourceJacobian16`
is purely imaginary. -/
theorem stabilityBenchmarkState_eigenvalues_pureImag :
    let q := idealPlasmaFieldsToFin16 stabilityBenchmarkState
    (0 < (idealPlasmaFieldsOfFin16 q).rhoI ∧ 0 < (idealPlasmaFieldsOfFin16 q).rhoE) ∧
      ((sourceJacobian16 stabilityBenchmarkParameters q).charpoly.map
        (algebraMap ℝ ℂ)).IsRoot 0 ∧
      ∀ lam : ℂ,
        ((sourceJacobian16 stabilityBenchmarkParameters q).charpoly.map
          (algebraMap ℝ ℂ)).IsRoot lam → lam.re = 0 := by
  dsimp only
  have hvalid := stabilityBenchmarkParameters_valid
  have hrhoI : 0 < (idealPlasmaFieldsOfFin16
      (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoI := by
    rw [idealPlasmaFieldsOfFin16_toFin16, stabilityBenchmarkState_def]; norm_num
  have hrhoE : 0 < (idealPlasmaFieldsOfFin16
      (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoE := by
    rw [idealPlasmaFieldsOfFin16_toFin16, stabilityBenchmarkState_def]; norm_num
  refine ⟨⟨hrhoI, hrhoE⟩,
    sourceJacobian16_charpoly_isRoot_zero stabilityBenchmarkParameters hvalid.1 _,
    fun lam hlam ↦ sourceJacobian16_eigenvalues_pureImag stabilityBenchmarkParameters hvalid.1
      hvalid.2 _ hrhoI hrhoE hlam⟩

/-! ### Section 2 Errata Counterexamples -/

/-- **Erratum (`siam_tf_hdg_paper.tex:264`)**: on `stabilityBenchmarkParameters` and
`stabilityBenchmarkState`, the real value `+(ω_p τ) √(ω_{p,i}^2 + ω_{p,e}^2)` printed without
the imaginary unit `i` is not an eigenvalue of `sourceJacobian16`, whereas
`i * (ω_p τ) √(ω_{p,i}^2 + ω_{p,e}^2)` is an eigenvalue. -/
theorem erratum_line264_missing_imag_unit :
    let P := stabilityBenchmarkParameters
    let q := idealPlasmaFieldsToFin16 stabilityBenchmarkState
    let s := idealPlasmaFieldsOfFin16 q
    let om : ℝ :=
      omegaPTau P * Real.sqrt (plasmaFreqSqI P s.rhoI + plasmaFreqSqE P s.rhoE)
    ¬ ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot (om : ℂ) ∧
      ((sourceJacobian16 P q).charpoly.map (algebraMap ℝ ℂ)).IsRoot
        (Complex.I * (om : ℂ)) := by
  dsimp only
  have hvalid := stabilityBenchmarkParameters_valid
  rcases (TwoFluidParameters.isPhysical_def stabilityBenchmarkParameters).mp hvalid.1 with
    ⟨hmI, hmE, hzI, hzE, hL, hc0⟩
  have hrhoI : 0 < (idealPlasmaFieldsOfFin16
      (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoI := by
    rw [idealPlasmaFieldsOfFin16_toFin16, stabilityBenchmarkState_def]; norm_num
  have hrhoE : 0 < (idealPlasmaFieldsOfFin16
      (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoE := by
    rw [idealPlasmaFieldsOfFin16_toFin16, stabilityBenchmarkState_def]; norm_num
  have hwpi2 : 0 < plasmaFreqSqI stabilityBenchmarkParameters
      (idealPlasmaFieldsOfFin16 (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoI := by
    rw [plasmaFreqSqI_def, TwoFluidParameters.alphaI_def]
    exact mul_pos hrhoI (sq_pos_of_ne_zero (div_ne_zero hzI hmI.ne'))
  have hwpe2 : 0 < plasmaFreqSqE stabilityBenchmarkParameters
      (idealPlasmaFieldsOfFin16 (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoE := by
    rw [plasmaFreqSqE_def, TwoFluidParameters.alphaE_def]
    exact mul_pos hrhoE (sq_pos_of_ne_zero (div_ne_zero hzE hmE.ne'))
  have homTau : 0 < omegaPTau stabilityBenchmarkParameters := by
    rw [omegaPTau_def]; exact mul_pos hc0 hL
  have hom_pos :
      0 < omegaPTau stabilityBenchmarkParameters *
        Real.sqrt (plasmaFreqSqI stabilityBenchmarkParameters
          (idealPlasmaFieldsOfFin16 (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoI +
          plasmaFreqSqE stabilityBenchmarkParameters
            (idealPlasmaFieldsOfFin16 (idealPlasmaFieldsToFin16 stabilityBenchmarkState)).rhoE) :=
    mul_pos homTau (Real.sqrt_pos.mpr (add_pos hwpi2 hwpe2))
  refine ⟨fun hroot ↦ ?_,
    (sourceJacobian16_charpoly_isRoot_longitudinal stabilityBenchmarkParameters hvalid.1 _
      (add_pos hwpi2 hwpe2).le).1⟩
  have hre := sourceJacobian16_eigenvalues_pureImag stabilityBenchmarkParameters hvalid.1 hvalid.2
    _ hrhoI hrhoE hroot
  rw [Complex.ofReal_re] at hre
  exact hom_pos.ne' hre

/-- **Erratum (`siam_tf_hdg_paper.tex:296-298`)**: omitting the square on
`ω_{p,e}^2 ω_{c,i} + sign(Z_i Z_e) ω_{p,i}^2 ω_{c,e}` in `literalSourceCubic` yields a negative
constant term on valid physical opposite-charge parameters, producing a strictly positive real
root. -/
theorem erratum_line297_literalSourceCubic_positive_root :
    ∃ (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ) (r : ℝ),
      P.IsPhysical ∧ P.IsQuasiNeutralSign ∧ 0 < rhoI ∧ 0 < rhoE ∧ 0 < r ∧
        (literalSourceCubic (plasmaFreqSqI P rhoI) (plasmaFreqSqE P rhoE)
          (cyclotronFreqI P B) (cyclotronFreqE P B) P.lightSpeedRatio
          (Real.sign (P.zI * P.zE))).toPoly.eval r = 0 := by
  let P : TwoFluidParameters :=
    { mI := 1
      mE := 1 / 2
      zI := 1
      zE := -1
      gamma := 5 / 3
      invSkinDepth := 1
      lightSpeedRatio := 1 }
  have hP : P.IsPhysical := by rw [TwoFluidParameters.isPhysical_def]; norm_num [P]
  have hQ : P.IsQuasiNeutralSign := by rw [TwoFluidParameters.isQuasiNeutralSign_def]; norm_num [P]
  have hB : Real.sqrt ((![0, 0, (1 : ℝ)]) ⬝ᵥ ![0, 0, (1 : ℝ)]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hwpi2 : plasmaFreqSqI P 3 = 3 := by
    rw [plasmaFreqSqI_def, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwpe2 : plasmaFreqSqE P 1 = 4 := by
    rw [plasmaFreqSqE_def, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hwci : cyclotronFreqI P ![0, 0, 1] = 1 := by
    rw [cyclotronFreqI_def, hB, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwce : cyclotronFreqE P ![0, 0, 1] = 2 := by
    rw [cyclotronFreqE_def, hB, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hsgn : Real.sign (P.zI * P.zE) = -1 := by
    rw [Real.sign_of_neg]; norm_num [P]
  set p := (literalSourceCubic (plasmaFreqSqI P 3) (plasmaFreqSqE P 1)
    (cyclotronFreqI P ![0, 0, 1]) (cyclotronFreqE P ![0, 0, 1]) P.lightSpeedRatio
    (Real.sign (P.zI * P.zE))).toPoly
  have hp_eq : p = (literalSourceCubic 3 4 1 2 1 (-1)).toPoly := by
    dsimp [p]; rw [hwpi2, hwpe2, hwci, hwce, hsgn]
  have hev0 : p.eval 0 = -2 := by
    rw [hp_eq, Cubic.eval_toPoly, literalSourceCubic_a, literalSourceCubic_b, literalSourceCubic_c,
      literalSourceCubic_d]
    norm_num
  have hev1 : p.eval 1 = 103 := by
    rw [hp_eq, Cubic.eval_toPoly, literalSourceCubic_a, literalSourceCubic_b, literalSourceCubic_c,
      literalSourceCubic_d]
    norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p.eval 0) (p.eval 1) := by rw [hev0, hev1]; norm_num
  obtain ⟨r, hrIcc, hreval⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    p.continuous.continuousOn h0_mem
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    linarith [hev0, hreval]
  exact ⟨P, 3, 1, ![0, 0, 1], r, hP, hQ, by norm_num, by norm_num,
    lt_of_le_of_ne hrIcc.1 hr_ne0.symm, hreval⟩

/-- **Erratum (`siam_tf_hdg_paper.tex:334`)**: the literal discriminant expression without the
`+ 2 ω_{c,i} ω_{c,e} (ω_{c,i} + ω_{c,e})^2` term fails to equal `(sourceCubic ...).discr` on
valid physical opposite-charge plasma parameters. -/
theorem erratum_line334_literal_discriminant_mismatch :
    ∃ (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ),
      P.IsPhysical ∧ P.IsQuasiNeutralSign ∧ 0 < rhoI ∧ 0 < rhoE ∧
        let wpi2 := plasmaFreqSqI P rhoI
        let wpe2 := plasmaFreqSqE P rhoE
        let wci := cyclotronFreqI P B
        let wce := cyclotronFreqE P B
        let c0 := P.lightSpeedRatio
        let ga := gammaA wpe2 wci wce c0
        let gb := gammaB wpi2 wci wce c0
        (sourceCubic wpi2 wpe2 wci wce c0 (Real.sign (P.zI * P.zE))).discr ≠
          (c0 ^ 2 * (wpi2 * wci - wpe2 * wce) + wci * wce * (wci - wce)) ^ 2 *
            (4 * (wci + wce) ^ 3 *
                (ga * wci ^ 3 * (ga - 1) ^ 2 + gb * wce ^ 3 * (gb - 1) ^ 2) +
              wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2 * ((gb - 1) ^ 2 + (ga - 1) ^ 2) +
              ga * gb * wci * wce *
                (19 * (wci + wce) ^ 4 + 12 * (wci + wce) ^ 3 * (ga * wci + gb * wce) +
                  (wci ^ 2 - wce ^ 2) ^ 2) -
              wci ^ 2 * wce ^ 2 * (wci + wce) ^ 2) := by
  let P : TwoFluidParameters :=
    { mI := 1
      mE := 1
      zI := 1
      zE := -1
      gamma := 5 / 3
      invSkinDepth := 1
      lightSpeedRatio := 1 }
  refine ⟨P, 1, 2, ![0, 0, 1],
    by rw [TwoFluidParameters.isPhysical_def]; norm_num [P],
    by rw [TwoFluidParameters.isQuasiNeutralSign_def]; norm_num [P],
    by norm_num, by norm_num, ?_⟩
  dsimp only
  have hB : Real.sqrt ((![0, 0, (1 : ℝ)]) ⬝ᵥ ![0, 0, (1 : ℝ)]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hwpi2 : plasmaFreqSqI P 1 = 1 := by
    rw [plasmaFreqSqI_def, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwpe2 : plasmaFreqSqE P 2 = 2 := by
    rw [plasmaFreqSqE_def, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hwci : cyclotronFreqI P ![0, 0, 1] = 1 := by
    rw [cyclotronFreqI_def, hB, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwce : cyclotronFreqE P ![0, 0, 1] = 1 := by
    rw [cyclotronFreqE_def, hB, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hsgn : Real.sign (P.zI * P.zE) = -1 := by rw [Real.sign_of_neg]; norm_num [P]
  have hc0 : P.lightSpeedRatio = 1 := rfl
  rw [hwpi2, hwpe2, hwci, hwce, hsgn, hc0, sourceCubic_discr_eq 1 2 1 1 1 zero_lt_one zero_lt_one,
    gammaA_def, gammaB_def]
  norm_num

/-- **Erratum (`siam_tf_hdg_paper.tex:342`)**: omitting the square on `(Γ_b - 1)` in line 342
makes `Γ_a Γ_b (19 + 12 (Γ_a + Γ_b)) + (Γ_a - 1)^2 + (Γ_b - 1) < 1` at `(Γ_a, Γ_b) = (1, 1/100)`,
realized by physical opposite-charge plasma parameters with strictly positive discriminant. -/
theorem erratum_line342_literal_gamma_cond_false :
    ∃ (P : TwoFluidParameters) (rhoI rhoE : ℝ) (B : Fin 3 → ℝ),
      P.IsPhysical ∧ P.IsQuasiNeutralSign ∧ 0 < rhoI ∧ 0 < rhoE ∧
        let wpi2 := plasmaFreqSqI P rhoI
        let wpe2 := plasmaFreqSqE P rhoE
        let wci := cyclotronFreqI P B
        let wce := cyclotronFreqE P B
        let c0 := P.lightSpeedRatio
        let ga := gammaA wpe2 wci wce c0
        let gb := gammaB wpi2 wci wce c0
        ga = 1 ∧ gb = 1 / 100 ∧
          ga * gb * (19 + 12 * (ga + gb)) + (ga - 1) ^ 2 + (gb - 1) < 1 ∧
          0 < (sourceCubic wpi2 wpe2 wci wce c0 (Real.sign (P.zI * P.zE))).discr := by
  let P : TwoFluidParameters :=
    { mI := 1
      mE := 1
      zI := 1
      zE := -1
      gamma := 5 / 3
      invSkinDepth := 1
      lightSpeedRatio := 1 }
  refine ⟨P, 1 / 50, 2, ![0, 0, 1],
    by rw [TwoFluidParameters.isPhysical_def]; norm_num [P],
    by rw [TwoFluidParameters.isQuasiNeutralSign_def]; norm_num [P],
    by norm_num, by norm_num, ?_⟩
  dsimp only
  have hB : Real.sqrt ((![0, 0, (1 : ℝ)]) ⬝ᵥ ![0, 0, (1 : ℝ)]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hwpi2 : plasmaFreqSqI P (1 / 50) = 1 / 50 := by
    rw [plasmaFreqSqI_def, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwpe2 : plasmaFreqSqE P 2 = 2 := by
    rw [plasmaFreqSqE_def, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hwci : cyclotronFreqI P ![0, 0, 1] = 1 := by
    rw [cyclotronFreqI_def, hB, TwoFluidParameters.alphaI_def]; norm_num [P]
  have hwce : cyclotronFreqE P ![0, 0, 1] = 1 := by
    rw [cyclotronFreqE_def, hB, TwoFluidParameters.alphaE_def]; norm_num [P]
  have hsgn : Real.sign (P.zI * P.zE) = -1 := by rw [Real.sign_of_neg]; norm_num [P]
  have hc0 : P.lightSpeedRatio = 1 := rfl
  rw [hwpi2, hwpe2, hwci, hwce, hsgn, hc0, gammaA_def, gammaB_def]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sourceCubic_discr_eq (1 / 50) 2 1 1 1 zero_lt_one zero_lt_one, gammaA_def, gammaB_def]
  norm_num

/-- **Erratum (`siam_tf_hdg_paper.tex:354`)**: every complex root of a Hurwitz quadratic
`z^2 + a₁ z + a₀ = 0` (`0 < a₁`, `0 < a₀`) satisfies `z.re < 0`, contradicting the printed
statement that roots have a `"strictly non-negative real component"`. -/
theorem erratum_line354_hurwitz_sign :
    (∀ (a₁ a₀ : ℝ), 0 < a₁ → 0 < a₀ →
      ∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re < 0) ∧
      ∃ (a₁ a₀ : ℝ) (z : ℂ), 0 < a₁ ∧ 0 < a₀ ∧
        z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 ∧ ¬ (0 ≤ z.re) :=
  ⟨fun a₁ a₀ ha₁ ha₀ z hz ↦ (ODE.forall_re_neg_of_quadratic_iff a₁ a₀).mpr ⟨ha₁, ha₀⟩ z hz,
   ⟨2, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end

end

end Papers.arxiv_2405_02182

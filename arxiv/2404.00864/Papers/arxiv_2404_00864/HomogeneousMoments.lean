module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2404_00864.Defs
public import Papers.arxiv_2404_00864.LikelihoodDefs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Homogeneous Moment Identities and Logarithmic Expectations for Multivariate-$t$ Laws

This module formalizes Appendix C.1 (`lem:qHomogeneous`, lines 2107–2261) of Hansen and Tong
(2024, `arXiv:2404.00864v1`), together with the repaired factorial formula for $\zeta_{p,q}$ and
the exact closed form of $\zeta_{2,1}$.

## Main declarations

* `zetaPQ`, `zetaPQ_def`: the Student-$t$ power-moment prefactor $\zeta_{p,q}$ (`line 2113`).
* `zetaPQ_two_mul_two_mul`, `zetaPQ_two_mul_zero`, and `zetaPQ_zero_two`–`zetaPQ_four_four`:
  the repaired factorial product formula for even integer $(p, q)$ and all special values.
* `zetaPQ_line2139_counterexample`, `zetaPQ_line2147_counterexample`: explicit counterexamples
  witnessing the two discrepancies in the source display formulas at lines 2139 and 2147.
* `tWeight`, `tWeight_def`, `convTWeight_eq_tWeight`: the score-damping weight
  $W(x) = (\nu + n) / (\nu + \|x\|^2)$.
* `integrable_tWeight_rpow_mul_multivariateTMeasure_iff`,
  `integral_tWeight_rpow_mul_multivariateTMeasure`: Lemma `lem:qHomogeneous` (i).
* `integrable_tWeight_rpow_mul_homogeneous_multivariateTMeasure`,
  `integral_tWeight_rpow_mul_homogeneous_multivariateTMeasure`: Lemma `lem:qHomogeneous` (ii).
* `integrable_log_betaMeasure`, `integral_log_betaMeasure`, `integrable_log_sq_betaMeasure`,
  `integral_log_sq_betaMeasure`: first and second logarithmic moments of `betaMeasure`.
* `integral_tWeight_mul_log_multivariateTMeasure`,
  `integral_tWeight_mul_log_mul_coord_multivariateTMeasure`,
  `integral_tWeight_mul_log_smul_vec_multivariateTMeasure`,
  `integral_log_one_add_norm_sq_div_multivariateTMeasure`,
  `integral_log_one_add_norm_sq_div_sq_multivariateTMeasure`: Lemma `lem:qHomogeneous` (iii).
* Cluster transport corollaries under `convTBaseMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder BigOperators Topology

namespace Papers.arxiv_2404_00864

/-! ### 1. The Moment Prefactor $\zeta_{p,q}$ and Algebraic Values -/

section ZetaPQ

/-- Power-moment prefactor $\zeta_{p,q}$ for $X \sim t_\nu(0, I_n)$ (`Convolt.tex` line 2113). -/
def zetaPQ (ν : ℝ) (n : ℕ) (p q : ℝ) : ℝ :=
  ((ν + n) / ν) ^ (p / 2) * (ν / 2) ^ (q / 2) *
    (Real.Gamma ((ν + n) / 2) / Real.Gamma (ν / 2)) *
    (Real.Gamma ((ν + p - q) / 2) / Real.Gamma ((ν + p + n) / 2))

theorem zetaPQ_def (ν : ℝ) (n : ℕ) (p q : ℝ) :
    zetaPQ ν n p q =
      ((ν + n) / ν) ^ (p / 2) * (ν / 2) ^ (q / 2) *
        (Real.Gamma ((ν + n) / 2) / Real.Gamma (ν / 2)) *
        (Real.Gamma ((ν + p - q) / 2) / Real.Gamma ((ν + p + n) / 2)) := by
  rfl

theorem zetaPQ_pos {ν : ℝ} (hν : 0 < ν) (n : ℕ) {p q : ℝ} (hp : -ν < p) (hq : q < ν + p) :
    0 < zetaPQ ν n p q := by
  rw [zetaPQ_def]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 0 < (ν + n) / ν := div_pos (by linarith) hν
  have h2 : 0 < ν / 2 := half_pos hν
  have hG1 : 0 < Real.Gamma ((ν + n) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  have hG3 : 0 < Real.Gamma ((ν + p - q) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG4 : 0 < Real.Gamma ((ν + p + n) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Repaired factorial product formula for `zetaPQ ν n (2 * m) (2 * j)` with `j ≤ m`
(`Convolt.tex` lines 2137–2140). -/
theorem zetaPQ_two_mul_two_mul {ν : ℝ} (hν : 0 < ν) (n : ℕ) {m j : ℕ} (hjm : j ≤ m) :
    zetaPQ ν n (2 * m) (2 * j) =
      ((ν + n) / ν) ^ m * ν ^ j *
        (∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ))) /
        (∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ))) := by
  rw [zetaPQ_def]
  have hm_eq : m = j + (m - j) := (Nat.add_sub_cancel' hjm).symm
  have harg1 : (ν + 2 * (m : ℝ) - 2 * (j : ℝ)) / 2 = ν / 2 + ((m - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjm]; ring
  have harg2 : (ν + 2 * (m : ℝ) + n) / 2 = (ν + n) / 2 + (m : ℝ) := by ring
  have hprod1 : (∏ k ∈ Finset.range (m - j), (ν / 2 + (k : ℝ))) =
      (2 : ℝ)⁻¹ ^ (m - j) * ∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ)) := by
    calc (∏ k ∈ Finset.range (m - j), (ν / 2 + (k : ℝ)))
        = ∏ k ∈ Finset.range (m - j), ((2 : ℝ)⁻¹ * (ν + 2 * (k : ℝ))) :=
          Finset.prod_congr rfl fun k _ => by ring
      _ = (∏ _k ∈ Finset.range (m - j), (2 : ℝ)⁻¹) *
            ∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ)) := Finset.prod_mul_distrib
      _ = (2 : ℝ)⁻¹ ^ (m - j) * ∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ)) := by
          simp [Finset.prod_const]
  have hprod2 : (∏ k ∈ Finset.range m, ((ν + n) / 2 + (k : ℝ))) =
      (2 : ℝ)⁻¹ ^ m * ∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ)) := by
    calc (∏ k ∈ Finset.range m, ((ν + n) / 2 + (k : ℝ)))
        = ∏ k ∈ Finset.range m, ((2 : ℝ)⁻¹ * (ν + n + 2 * (k : ℝ))) :=
          Finset.prod_congr rfl fun k _ => by ring
      _ = (∏ _k ∈ Finset.range m, (2 : ℝ)⁻¹) *
            ∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ)) := Finset.prod_mul_distrib
      _ = (2 : ℝ)⁻¹ ^ m * ∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ)) := by
          simp [Finset.prod_const]
  rw [show (2 * (m : ℝ)) / 2 = m by ring, show (2 * (j : ℝ)) / 2 = j by ring,
    Real.rpow_natCast, Real.rpow_natCast, harg1, harg2,
    ← Real.prod_range_add_mul_Gamma (half_pos hν) (m - j),
    ← Real.prod_range_add_mul_Gamma (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      0 < (ν + (n : ℝ)) / 2) m, hprod1, hprod2, div_pow ν 2 j]
  have hGν : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hGνn : Real.Gamma ((ν + n) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hPνn : (∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ =>
      by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have h2p : ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ)⁻¹ ^ (m - j) * ((2 : ℝ)⁻¹ ^ m)⁻¹ = 1 := by
    have hm2 : (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ (m - j) := by
      conv_lhs => rw [hm_eq, pow_add]
    rw [← inv_pow, hm2]
    field_simp
  calc
    ((ν + n) / ν) ^ m * (ν ^ j / 2 ^ j) *
        (Real.Gamma ((ν + n) / 2) / Real.Gamma (ν / 2)) *
        (((2 : ℝ)⁻¹ ^ (m - j) * ∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ))) *
          Real.Gamma (ν / 2) /
          (((2 : ℝ)⁻¹ ^ m * ∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ))) *
            Real.Gamma ((ν + n) / 2)))
      = ((ν + n) / ν) ^ m * ν ^ j *
          (∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ))) /
          (∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ))) *
          (((2 : ℝ) ^ j)⁻¹ * (2 : ℝ)⁻¹ ^ (m - j) * ((2 : ℝ)⁻¹ ^ m)⁻¹) *
          (Real.Gamma (ν / 2) / Real.Gamma (ν / 2)) *
          (Real.Gamma ((ν + n) / 2) / Real.Gamma ((ν + n) / 2)) := by ring
    _ = ((ν + n) / ν) ^ m * ν ^ j *
          (∏ k ∈ Finset.range (m - j), (ν + 2 * (k : ℝ))) /
          (∏ k ∈ Finset.range m, (ν + n + 2 * (k : ℝ))) := by
        rw [h2p, div_self hGν, div_self hGνn, mul_one, mul_one, mul_one]

/-- When `q = 0` and `p = 2 * m`, `Convolt.tex` line 2139 holds without correction. -/
theorem zetaPQ_two_mul_zero {ν : ℝ} (hν : 0 < ν) (n m : ℕ) :
    zetaPQ ν n (2 * m) 0 =
      ((ν + n) / ν) ^ m * ∏ k ∈ Finset.range m, (ν + 2 * (k : ℝ)) / (ν + n + 2 * (k : ℝ)) := by
  simpa [Finset.prod_div_distrib, mul_div_assoc] using
    zetaPQ_two_mul_two_mul hν n (Nat.zero_le m)

theorem zetaPQ_zero_two {ν : ℝ} (hν : 2 < ν) (n : ℕ) :
    zetaPQ ν n 0 2 = ν / (ν - 2) := by
  rw [zetaPQ_def]
  have hG : Real.Gamma (ν / 2) = (ν / 2 - 1) * Real.Gamma (ν / 2 - 1) := by
    conv_lhs => rw [show ν / 2 = (ν / 2 - 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG1 : Real.Gamma (ν / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((ν + n) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [zero_div, Real.rpow_zero, one_mul, div_self two_ne_zero, Real.rpow_one,
    show (ν + 0 - 2) / 2 = ν / 2 - 1 by ring, show (ν + 0 + (n : ℝ)) / 2 = (ν + n) / 2 by ring, hG]
  field_simp

theorem zetaPQ_zero_four {ν : ℝ} (hν : 4 < ν) (n : ℕ) :
    zetaPQ ν n 0 4 = ν ^ 2 / ((ν - 2) * (ν - 4)) := by
  rw [zetaPQ_def]
  have hprod := Real.prod_range_add_mul_Gamma (by linarith : 0 < ν / 2 - 2) 2
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hprod
  have hG : Real.Gamma (ν / 2) = (ν / 2 - 2 + 0) * (ν / 2 - 2 + 1) * Real.Gamma (ν / 2 - 2) := by
    simpa [show ν / 2 - 2 + (2 : ℕ) = ν / 2 by norm_num] using hprod.symm
  have hG' : Real.Gamma (ν / 2) = ((ν - 4) / 2) * ((ν - 2) / 2) * Real.Gamma (ν / 2 - 2) := by
    rw [hG]; ring
  have hG1 : Real.Gamma (ν / 2 - 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((ν + n) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hG1' : Real.Gamma ((ν - 2 ^ 2) / 2) ≠ 0 := by
    rw [show (ν - 2 ^ 2) / 2 = ν / 2 - 2 by ring]
    exact hG1
  rw [zero_div, Real.rpow_zero, one_mul, show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast,
    show (ν + 0 - 4) / 2 = ν / 2 - 2 by ring, show (ν + 0 + (n : ℝ)) / 2 = (ν + n) / 2 by ring,
    hG']
  field_simp [hG1', hG2]

theorem zetaPQ_two_zero {ν : ℝ} (hν : 0 < ν) (n : ℕ) : zetaPQ ν n 2 0 = 1 := by
  have h := zetaPQ_two_mul_two_mul hν n (m := 1) (j := 0) (Nat.zero_le 1)
  norm_num [Finset.prod_range_one] at h
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h]; field_simp

theorem zetaPQ_two_two {ν : ℝ} (hν : 0 < ν) (n : ℕ) : zetaPQ ν n 2 2 = 1 := by
  have h := zetaPQ_two_mul_two_mul hν n (m := 1) (j := 1) le_rfl
  norm_num [Finset.prod_range_one] at h
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h]; field_simp

/-- Exact closed form of $\zeta_{2,1}$, correcting `Convolt.tex` line 2147. -/
theorem zetaPQ_two_one {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    zetaPQ ν n 2 1 = √(2 / ν) * (Real.Gamma ((ν + 1) / 2) / Real.Gamma (ν / 2)) := by
  rw [zetaPQ_def]
  have hsqrt : (ν / 2) ^ ((1 : ℝ) / 2) = √(ν / 2) := (Real.sqrt_eq_rpow (ν / 2)).symm
  have hGνn : Real.Gamma ((ν + n) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_self two_ne_zero, Real.rpow_one, hsqrt, show (ν + 2 - 1) / 2 = (ν + 1) / 2 by ring,
    show (ν + 2 + (n : ℝ)) / 2 = (ν + n) / 2 + 1 by ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n] : (ν + (n : ℝ)) / 2 ≠ 0),
    Real.sqrt_div zero_le_two, Real.sqrt_div hν.le]
  have hsqrt_ne : √ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hsqrt2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp
  simp only [Real.sq_sqrt hν.le, Real.sq_sqrt zero_le_two]

theorem zetaPQ_four_two {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    zetaPQ ν n 4 2 = (ν + n) / (ν + n + 2) := by
  have h := zetaPQ_two_mul_two_mul hν n (m := 2) (j := 1) (by omega)
  norm_num [Finset.prod_range_succ, Finset.prod_range_zero] at h
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hνn2 : ν + (n : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h]; field_simp

theorem zetaPQ_four_zero {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    zetaPQ ν n 4 0 = (ν + 2) * (ν + n) / (ν * (ν + n + 2)) := by
  have h := zetaPQ_two_mul_two_mul hν n (m := 2) (j := 0) (by omega)
  norm_num [Finset.prod_range_succ, Finset.prod_range_zero] at h
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hνn2 : ν + (n : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h]; field_simp

theorem zetaPQ_four_four {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    zetaPQ ν n 4 4 = (ν + n) / (ν + n + 2) := by
  have h := zetaPQ_two_mul_two_mul hν n (m := 2) (j := 2) le_rfl
  norm_num [Finset.prod_range_succ, Finset.prod_range_zero] at h
  have hνn : ν + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hνn2 : ν + (n : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h]; field_simp

/-- Counterexample to `Convolt.tex` (`arXiv:2404.00864v1`, line 2139) when `q ≠ 0`: at
`ν = 2`, `n = 1`, `p = 2`, `q = 2`, `zetaPQ 2 1 2 2 = 1` whereas the displayed RHS is `2`. -/
theorem zetaPQ_line2139_counterexample :
    zetaPQ 2 1 2 2 = 1 ∧
      ((2 + 1 : ℝ) / 2) ^ ((2 : ℝ) / 2) * (2 / 2 : ℝ) ^ ((2 : ℝ) / 2) *
          (∏ k ∈ Finset.range (2 / 2), (2 + 2 + 2 * (k : ℝ)) / (2 + 1 + 2 * k)) = 2 ∧
      zetaPQ 2 1 2 2 ≠
        ((2 + 1 : ℝ) / 2) ^ ((2 : ℝ) / 2) * (2 / 2 : ℝ) ^ ((2 : ℝ) / 2) *
          (∏ k ∈ Finset.range (2 / 2), (2 + 2 + 2 * (k : ℝ)) / (2 + 1 + 2 * k)) := by
  have h1 : zetaPQ 2 1 2 2 = 1 := zetaPQ_two_two two_pos 1
  have h2 : ((2 + 1 : ℝ) / 2) ^ ((2 : ℝ) / 2) * (2 / 2 : ℝ) ^ ((2 : ℝ) / 2) *
      (∏ k ∈ Finset.range (2 / 2), (2 + 2 + 2 * (k : ℝ)) / (2 + 1 + 2 * k)) = 2 := by
    norm_num [Finset.prod_range_one]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample to `Convolt.tex` (`arXiv:2404.00864v1`, line 2147): at `ν = 2`, `n = 1`,
`zetaPQ 2 1 2 1 = √π / 2` whereas `((ν + 1) / ν) * √(ν / 2)` is `3 / 2`. -/
theorem zetaPQ_line2147_counterexample :
    zetaPQ 2 1 2 1 = √π / 2 ∧
      ((2 + 1 : ℝ) / 2) * √(2 / 2) = 3 / 2 ∧
      zetaPQ 2 1 2 1 ≠ ((2 + 1 : ℝ) / 2) * √(2 / 2) := by
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have h1 : zetaPQ 2 1 2 1 = √π / 2 := by
    rw [zetaPQ_two_one two_pos 1]
    norm_num [hG]
  have h2 : ((2 + 1 : ℝ) / 2) * √(2 / 2) = 3 / 2 := by norm_num
  have hlt : √π / 2 < 3 / 2 := by
    have hs : √π ≤ 2 := by
      calc
        √π ≤ √4 := Real.sqrt_le_sqrt Real.pi_le_four
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith
  exact ⟨h1, h2, by rw [h1, h2]; exact hlt.ne⟩

end ZetaPQ

/-! ### 2. Weight Function and Lemma `lem:qHomogeneous` (i)–(ii) -/

section WeightAndHomogeneous

/-- Score-damping weight $W(x) = (\nu + n) / (\nu + \|x\|^2)$ (`Convolt.tex` line 2111). -/
def tWeight {α : Type*} [Fintype α] (ν : ℝ) (x : EuclideanSpace ℝ α) : ℝ :=
  (ν + Fintype.card α) / (ν + ‖x‖ ^ 2)

theorem tWeight_def {α : Type*} [Fintype α] (ν : ℝ) (x : EuclideanSpace ℝ α) :
    tWeight ν x = (ν + Fintype.card α) / (ν + ‖x‖ ^ 2) := by
  rfl

theorem convTWeight_eq_tWeight {κ : Type*} {ι : κ → Type*} [∀ k, Fintype (ι k)]
    {k : κ} (ν : ℝ) (x : EuclideanSpace ℝ (ι k)) :
    convTWeight ι ν x = tWeight ν x := by
  rw [convTWeight_def, tWeight_def]

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma multivariateTPDFReal_mul_tWeight_rpow {ν p : ℝ} (hν : 0 < ν) (hp : -ν < p)
    (x : EuclideanSpace ℝ α) :
    TauCeti.Probability.multivariateTPDFReal (0 : EuclideanSpace ℝ α) 1 ν x *
        tWeight ν x ^ (p / 2) =
      zetaPQ ν (Fintype.card α) p 0 *
        TauCeti.Probability.multivariateTPDFReal (0 : EuclideanSpace ℝ α)
          ((ν / (ν + p)) • 1) (ν + p) x := by
  have hνp : 0 < ν + p := by linarith
  have hc : 0 < ν / (ν + p) := div_pos hν hνp
  have hSc : ((ν / (ν + p)) • (1 : Matrix α α ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hinv : ((ν / (ν + p)) • (1 : Matrix α α ℝ))⁻¹ = ((ν + p) / ν) • 1 := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' (1 : Matrix α α ℝ) (Units.mk0 _ hc.ne') (by simp)
  have hdet : √(((ν / (ν + p)) ^ Fintype.card α * (1 : Matrix α α ℝ).det)) =
      (ν / (ν + p)) ^ ((Fintype.card α : ℝ) / 2) := by
    rw [Matrix.det_one, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hc.le, mul_one_div]
  have hq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have h1q : 0 < 1 + ‖x‖ ^ 2 / ν := by positivity
  have hw_pow : tWeight ν x ^ (p / 2) =
      ((ν + Fintype.card α) / ν) ^ (p / 2) * (1 + ‖x‖ ^ 2 / ν) ^ (-p / 2) := by
    have hw : tWeight ν x = ((ν + Fintype.card α) / ν) * (1 + ‖x‖ ^ 2 / ν)⁻¹ := by
      rw [tWeight_def]; field_simp
    rw [hw, Real.mul_rpow (by positivity) (inv_nonneg.mpr h1q.le), Real.inv_rpow h1q.le,
      ← Real.rpow_neg h1q.le, neg_div]
  have hrpow_mul : (1 + ‖x‖ ^ 2 / ν) ^ (-((ν + Fintype.card α) / 2)) *
      (1 + ‖x‖ ^ 2 / ν) ^ (-p / 2) =
      (1 + ‖x‖ ^ 2 / ν) ^ (-((ν + p + Fintype.card α) / 2)) := by
    rw [← Real.rpow_add h1q]; congr 1; ring
  have hden_eq : ((ν + p) * π) ^ ((Fintype.card α : ℝ) / 2) *
      (ν / (ν + p)) ^ ((Fintype.card α : ℝ) / 2) = (ν * π) ^ ((Fintype.card α : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hc.le]; congr 1; field_simp
  have hquad : 1 + ⟪x - 0, (((ν + p) / ν) • (1 : Matrix α α ℝ)).toEuclideanLin (x - 0)⟫ /
      (ν + p) = 1 + ‖x‖ ^ 2 / ν := by
    simp only [sub_zero, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef 0 hν Matrix.PosDef.one,
    TauCeti.Probability.multivariateTPDFReal_of_posDef 0 hνp hSc, hinv, Matrix.det_smul, hdet,
    hquad, zetaPQ_def, hw_pow]
  simp only [sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.det_one, Real.sqrt_one, mul_one, zero_div, Real.rpow_zero]
  have hGν : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hGνp : Real.Gamma ((ν + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hνp)).ne'
  have hGνpd : Real.Gamma ((ν + p + Fintype.card α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])).ne'
  have hπ1 : (ν * π) ^ ((Fintype.card α : ℝ) / 2) ≠ 0 := by positivity
  calc
    Real.Gamma ((ν + Fintype.card α) / 2) /
        (Real.Gamma (ν / 2) * (ν * π) ^ ((Fintype.card α : ℝ) / 2)) *
        (1 + ‖x‖ ^ 2 / ν) ^ (-((ν + Fintype.card α) / 2)) *
        (((ν + Fintype.card α) / ν) ^ (p / 2) * (1 + ‖x‖ ^ 2 / ν) ^ (-p / 2))
      = ((ν + Fintype.card α) / ν) ^ (p / 2) *
          (Real.Gamma ((ν + Fintype.card α) / 2) /
            (Real.Gamma (ν / 2) * (ν * π) ^ ((Fintype.card α : ℝ) / 2))) *
          ((1 + ‖x‖ ^ 2 / ν) ^ (-((ν + Fintype.card α) / 2)) *
            (1 + ‖x‖ ^ 2 / ν) ^ (-p / 2)) := by ring
    _ = ((ν + Fintype.card α) / ν) ^ (p / 2) *
          (Real.Gamma ((ν + Fintype.card α) / 2) / Real.Gamma (ν / 2)) *
          (Real.Gamma ((ν + p) / 2) / Real.Gamma ((ν + p + Fintype.card α) / 2)) *
          (Real.Gamma ((ν + p + Fintype.card α) / 2) /
            (Real.Gamma ((ν + p) / 2) * ((ν + p) * π) ^ ((Fintype.card α : ℝ) / 2) *
              (ν / (ν + p)) ^ ((Fintype.card α : ℝ) / 2)) *
            (1 + ‖x‖ ^ 2 / ν) ^ (-((ν + p + Fintype.card α) / 2))) := by
        rw [hrpow_mul, mul_assoc (Real.Gamma ((ν + p) / 2)), hden_eq]
        field_simp

private lemma multivariateTPDFReal_smul_tWeight_rpow_fun {ν p : ℝ} (hν : 0 < ν) (hp : -ν < p)
    (g : EuclideanSpace ℝ α → ℝ) :
    (fun x => TauCeti.Probability.multivariateTPDFReal (0 : EuclideanSpace ℝ α) 1 ν x •
        (tWeight ν x ^ (p / 2) * g x)) =
      fun x => zetaPQ ν (Fintype.card α) p 0 *
        (TauCeti.Probability.multivariateTPDFReal (0 : EuclideanSpace ℝ α)
          ((ν / (ν + p)) • 1) (ν + p) x • g x) := by
  funext x
  simp only [smul_eq_mul, ← mul_assoc, multivariateTPDFReal_mul_tWeight_rpow hν hp]

/-- Lemma `lem:qHomogeneous` (i), integrability equivalence (`Convolt.tex` line 2116). -/
theorem integrable_tWeight_rpow_mul_multivariateTMeasure_iff {ν p : ℝ} (hν : 0 < ν) (hp : -ν < p)
    (g : EuclideanSpace ℝ α → ℝ) :
    Integrable (fun x => tWeight ν x ^ (p / 2) * g x)
        (TauCeti.Probability.multivariateTMeasure 0 1 ν) ↔
      Integrable g
        (TauCeti.Probability.multivariateTMeasure 0 ((ν / (ν + p)) • 1) (ν + p)) := by
  have hνp : 0 < ν + p := by linarith
  have hSc : ((ν / (ν + p)) • (1 : Matrix α α ℝ)).PosDef := Matrix.PosDef.one.smul (div_pos hν hνp)
  have hpdf (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (r : ℝ) :
      TauCeti.Probability.multivariateTPDF m S r =
        fun x => ENNReal.ofReal (TauCeti.Probability.multivariateTPDFReal m S r x) :=
    funext fun x => TauCeti.Probability.multivariateTPDF_eq_ofReal m S r x
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hν Matrix.PosDef.one,
    TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hνp hSc, hpdf, hpdf,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateTPDFReal 0 1 ν).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateTPDFReal_nonneg 0 1 ν)),
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateTPDFReal 0 ((ν / (ν + p)) • 1)
        (ν + p)).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateTPDFReal_nonneg 0 ((ν / (ν + p)) • 1) (ν + p))),
    multivariateTPDFReal_smul_tWeight_rpow_fun hν hp g, integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (zetaPQ_pos hν (Fintype.card α) hp (by linarith)).ne')]

/-- Lemma `lem:qHomogeneous` (i), expectation identity (`Convolt.tex` lines 2116–2119). -/
theorem integral_tWeight_rpow_mul_multivariateTMeasure {ν p : ℝ} (hν : 0 < ν) (hp : -ν < p)
    (g : EuclideanSpace ℝ α → ℝ) :
    ∫ x, tWeight ν x ^ (p / 2) * g x ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      zetaPQ ν (Fintype.card α) p 0 *
        ∫ y, g y ∂(TauCeti.Probability.multivariateTMeasure 0 ((ν / (ν + p)) • 1) (ν + p)) := by
  have hνp : 0 < ν + p := by linarith
  have hSc : ((ν / (ν + p)) • (1 : Matrix α α ℝ)).PosDef := Matrix.PosDef.one.smul (div_pos hν hνp)
  have hpdf (m : EuclideanSpace ℝ α) (S : Matrix α α ℝ) (r : ℝ) :
      TauCeti.Probability.multivariateTPDF m S r =
        fun x => ENNReal.ofReal (TauCeti.Probability.multivariateTPDFReal m S r x) :=
    funext fun x => TauCeti.Probability.multivariateTPDF_eq_ofReal m S r x
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hν Matrix.PosDef.one,
    TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hνp hSc, hpdf, hpdf,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateTPDFReal 0 1 ν).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateTPDFReal_nonneg 0 1 ν)),
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateTPDFReal 0 ((ν / (ν + p)) • 1)
        (ν + p)).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateTPDFReal_nonneg 0 ((ν / (ν + p)) • 1) (ν + p))),
    multivariateTPDFReal_smul_tWeight_rpow_fun hν hp g, integral_const_mul]

private lemma multivariateTMeasure_smul_one_eq_map_gaussian_chiSquared {ν p : ℝ}
    (hν : 0 < ν) (hνp : 0 < ν + p) :
    TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) ((ν / (ν + p)) • 1)
        (ν + p) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ α) 1).prod
        (TauCeti.Probability.chiSquaredMeasure (ν + p))).map
        fun zv => √(ν / zv.2) • zv.1 := by
  have hc : 0 < ν / (ν + p) := div_pos hν hνp
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (ν + p)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hνp.le
  have hG : (multivariateGaussian (0 : EuclideanSpace ℝ α) 1).map (fun z => √(ν / (ν + p)) • z) =
      multivariateGaussian (0 : EuclideanSpace ℝ α) ((ν / (ν + p)) • 1) := by
    simpa [Real.sq_sqrt hc.le] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ α) Matrix.PosSemidef.one 0 √(ν / (ν + p))
  rw [TauCeti.Probability.multivariateTMeasure_of_posSemidef 0 hνp
      (Matrix.PosSemidef.one.smul hc.le), ← hG,
    ← Measure.map_id (μ := TauCeti.Probability.chiSquaredMeasure (ν + p)),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (TauCeti.Probability.ae_pos_chiSquaredMeasure hνp)] with zv hv
  dsimp only [Function.comp_apply, Prod.map, id_eq]
  rw [zero_add, smul_smul, ← Real.sqrt_mul (div_pos hνp hv).le]
  congr 2
  field_simp

private lemma aestronglyMeasurable_of_integrable_multivariateGaussian_one {ν p : ℝ}
    (hν : 0 < ν) (hνp : 0 < ν + p) {g : EuclideanSpace ℝ α → ℝ}
    (hg : Integrable g (multivariateGaussian (0 : EuclideanSpace ℝ α) 1)) :
    AEStronglyMeasurable g
      (TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) ((ν / (ν + p)) • 1)
        (ν + p)) := by
  set g' := hg.aestronglyMeasurable.mk g
  have hae : g =ᵐ[multivariateGaussian (0 : EuclideanSpace ℝ α) 1] g' :=
    hg.aestronglyMeasurable.ae_eq_mk
  have hvol : g =ᵐ[(volume : Measure (EuclideanSpace ℝ α))] g' := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
      Filter.EventuallyEq, ae_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)] at hae
    refine hae.mono fun x hx => hx ?_
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact (ENNReal.ofReal_pos.mpr
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 x)).ne'
  have hSc : ((ν / (ν + p)) • (1 : Matrix α α ℝ)).PosDef := Matrix.PosDef.one.smul (div_pos hν hνp)
  refine ⟨g', hg.aestronglyMeasurable.stronglyMeasurable_mk, ?_⟩
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hνp hSc,
    Filter.EventuallyEq, ae_withDensity_iff (TauCeti.Probability.measurable_multivariateTPDF 0 _ _)]
  exact hvol.mono fun x hx _ => hx

private lemma homogeneous_scaleMixture_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {ν q : ℝ} (hν : 0 < ν)
    {g : E → ℝ} (hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ q * g x)
    (P : Measure (E × ℝ)) (hP : ∀ᵐ zv ∂P, 0 < zv.2) :
    (fun zv : E × ℝ => g (√(ν / zv.2) • zv.1)) =ᵐ[P]
      fun zv => g zv.1 * (ν ^ (q / 2) * zv.2 ^ (-(q / 2))) := by
  filter_upwards [hP] with zv hv
  have hc : 0 < √(ν / zv.2) := Real.sqrt_pos.mpr (div_pos hν hv)
  have hrpow : √(ν / zv.2) ^ q = ν ^ (q / 2) * zv.2 ^ (-(q / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hν hv).le, one_div_mul_eq_div,
      Real.div_rpow hν.le hv.le, div_eq_mul_inv, ← Real.rpow_neg hv.le]
  rw [hg_hom _ hc zv.1, hrpow, mul_comm]

/-- Lemma `lem:qHomogeneous` (ii), integrability (`Convolt.tex` lines 2121–2124). -/
theorem integrable_tWeight_rpow_mul_homogeneous_multivariateTMeasure {ν p q : ℝ}
    (hν : 0 < ν) (hp : -ν < p) (hq : q < ν + p) {g : EuclideanSpace ℝ α → ℝ}
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ q * g x)
    (hg_int : Integrable g (multivariateGaussian 0 (1 : Matrix α α ℝ))) :
    Integrable (fun x => tWeight ν x ^ (p / 2) * g x)
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  have hνp : 0 < ν + p := by linarith
  rw [integrable_tWeight_rpow_mul_multivariateTMeasure_iff hν hp]
  have hmeas := aestronglyMeasurable_of_integrable_multivariateGaussian_one hν hνp hg_int
  rw [multivariateTMeasure_smul_one_eq_map_gaussian_chiSquared hν hνp] at hmeas ⊢
  rw [integrable_map_measure hmeas (by fun_prop)]
  have hchi : Integrable (fun v : ℝ => ν ^ (q / 2) * v ^ (-(q / 2)))
      (TauCeti.Probability.chiSquaredMeasure (ν + p)) :=
    ((TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hνp _).mpr
      (by linarith)).const_mul _
  exact (hg_int.mul_prod hchi).congr (homogeneous_scaleMixture_ae_eq hν hg_hom _
    (Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_chiSquaredMeasure hνp))).symm

/-- Lemma `lem:qHomogeneous` (ii), expectation identity (`Convolt.tex` lines 2121–2124). -/
theorem integral_tWeight_rpow_mul_homogeneous_multivariateTMeasure {ν p q : ℝ}
    (hν : 0 < ν) (hp : -ν < p) (hq : q < ν + p) {g : EuclideanSpace ℝ α → ℝ}
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ q * g x)
    (hg_int : Integrable g (multivariateGaussian 0 (1 : Matrix α α ℝ))) :
    ∫ x, tWeight ν x ^ (p / 2) * g x ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      zetaPQ ν (Fintype.card α) p q * ∫ z, g z ∂(multivariateGaussian 0 (1 : Matrix α α ℝ)) := by
  have hνp : 0 < ν + p := by linarith
  have hmeas := aestronglyMeasurable_of_integrable_multivariateGaussian_one hν hνp hg_int
  rw [multivariateTMeasure_smul_one_eq_map_gaussian_chiSquared hν hνp] at hmeas
  rw [integral_tWeight_rpow_mul_multivariateTMeasure hν hp,
    multivariateTMeasure_smul_one_eq_map_gaussian_chiSquared hν hνp,
    integral_map (by fun_prop) hmeas]
  have hae := homogeneous_scaleMixture_ae_eq hν hg_hom
    ((multivariateGaussian (0 : EuclideanSpace ℝ α) 1).prod
      (TauCeti.Probability.chiSquaredMeasure (ν + p)))
    (Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_chiSquaredMeasure hνp))
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (ν + p)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hνp.le
  rw [integral_congr_ae hae,
    integral_prod_mul (f := g) (g := fun v : ℝ => ν ^ (q / 2) * v ^ (-(q / 2))),
    integral_const_mul, TauCeti.Probability.integral_rpow_chiSquaredMeasure hνp (by linarith)]
  have hpow2 : ν ^ (q / 2) * (2 : ℝ) ^ (-(q / 2)) = (ν / 2) ^ (q / 2) := by
    rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
      ← Real.mul_rpow hν.le (inv_nonneg.mpr zero_le_two), ← div_eq_mul_inv]
  have hGνp : Real.Gamma ((ν + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hνp)).ne'
  rw [zetaPQ_def, zetaPQ_def, show (0 : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one,
    sub_zero, show (ν + p) / 2 + -(q / 2) = (ν + p - q) / 2 by ring]
  calc
    ((ν + Fintype.card α) / ν) ^ (p / 2) * (Real.Gamma ((ν + Fintype.card α) / 2) /
        Real.Gamma (ν / 2)) * (Real.Gamma ((ν + p) / 2) /
        Real.Gamma ((ν + p + Fintype.card α) / 2)) *
        ((∫ z, g z ∂multivariateGaussian 0 1) *
          (ν ^ (q / 2) * (2 ^ (-(q / 2)) * Real.Gamma ((ν + p - q) / 2) /
            Real.Gamma ((ν + p) / 2))))
      = ((ν + Fintype.card α) / ν) ^ (p / 2) * (ν ^ (q / 2) * (2 : ℝ) ^ (-(q / 2))) *
          (Real.Gamma ((ν + Fintype.card α) / 2) / Real.Gamma (ν / 2)) *
          (Real.Gamma ((ν + p - q) / 2) / Real.Gamma ((ν + p + Fintype.card α) / 2)) *
          (Real.Gamma ((ν + p) / 2) / Real.Gamma ((ν + p) / 2)) *
          ∫ z, g z ∂multivariateGaussian 0 1 := by ring
    _ = ((ν + Fintype.card α) / ν) ^ (p / 2) * (ν / 2) ^ (q / 2) *
          (Real.Gamma ((ν + Fintype.card α) / 2) / Real.Gamma (ν / 2)) *
          (Real.Gamma ((ν + p - q) / 2) / Real.Gamma ((ν + p + Fintype.card α) / 2)) *
          ∫ z, g z ∂multivariateGaussian 0 1 := by rw [hpow2, div_self hGνp, mul_one]

end WeightAndHomogeneous

/-! ### 3. Beta Logarithmic Moments and Lemma `lem:qHomogeneous` (iii) -/

section BetaLogMoments

private lemma Ioi_neg_subset_integrableExpSet_log_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.Ioi (-a) ⊆ integrableExpSet Real.log (betaMeasure a b) := by
  intro t ht
  rw [integrableExpSet, Set.mem_ofPred_eq]
  have hint : Integrable (fun x : ℝ => x ^ t * (1 - x) ^ (0 : ℝ)) (betaMeasure a b) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb).mpr
      ⟨by linarith [Set.mem_Ioi.mp ht], by linarith⟩
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx
  rw [Real.rpow_zero, mul_one, Real.rpow_def_of_pos hx.1, mul_comm t]

private lemma zero_mem_interior_integrableExpSet_log_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℝ) ∈ interior (integrableExpSet Real.log (betaMeasure a b)) :=
  interior_maximal (Ioi_neg_subset_integrableExpSet_log_beta ha hb) isOpen_Ioi (neg_lt_zero.mpr ha)

private lemma cgf_log_betaMeasure_eventuallyEq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cgf Real.log (betaMeasure a b) =ᶠ[𝓝 0]
      fun t => Real.log (Real.Gamma (a + t)) - Real.log (Real.Gamma (a + b + t)) +
        (Real.log (Real.Gamma b) - Real.log (beta a b)) := by
  filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr ha)] with t ht
  have hat : 0 < a + t := by linarith [Set.mem_Ioi.mp ht]
  have hmgf : mgf Real.log (betaMeasure a b) t = beta (a + t) b / beta a b := by
    rw [mgf]
    calc
      ∫ x, Real.exp (t * Real.log x) ∂betaMeasure a b =
          ∫ x, x ^ t * (1 - x) ^ (0 : ℝ) ∂betaMeasure a b := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx
        rw [Real.rpow_zero, mul_one, Real.rpow_def_of_pos hx.1, mul_comm t]
      _ = beta (a + t) b / beta a b := by
        simpa using TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
          (q := t) (s := 0) ha hb hat (by simpa using hb)
  rw [cgf, hmgf, Real.log_div (beta_pos hat hb).ne' (beta_pos ha hb).ne', beta,
    Real.log_div (mul_pos (Real.Gamma_pos_of_pos hat) (Real.Gamma_pos_of_pos hb)).ne'
      (Real.Gamma_pos_of_pos (add_pos hat hb)).ne',
    Real.log_mul (Real.Gamma_pos_of_pos hat).ne' (Real.Gamma_pos_of_pos hb).ne',
    show a + t + b = a + b + t by ring]
  ring

private lemma hasDerivAt_log_beta_cgf_model {a b t : ℝ} (ha : 0 < a + t) (hb : 0 < b) :
    HasDerivAt
      (fun u => Real.log (Real.Gamma (a + u)) - Real.log (Real.Gamma (a + b + u)) +
        (Real.log (Real.Gamma b) - Real.log (beta a b)))
      (Real.digamma (a + t) - Real.digamma (a + b + t)) t := by
  have h1 : HasDerivAt (fun u => Real.log (Real.Gamma (a + u))) (Real.digamma (a + t)) t := by
    have hg := Real.hasDerivAt_log_Gamma (x := a + t) fun m => by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hlin : HasDerivAt (fun u : ℝ => a + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add a
    simpa [Function.comp_def, mul_one] using hg.comp t hlin
  have h2 : HasDerivAt (fun u => Real.log (Real.Gamma (a + b + u)))
      (Real.digamma (a + b + t)) t := by
    have hg := Real.hasDerivAt_log_Gamma (x := a + b + t) fun m => by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hlin : HasDerivAt (fun u : ℝ => a + b + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (a + b)
    simpa [Function.comp_def, mul_one] using hg.comp t hlin
  exact (h1.sub h2).add_const _

/-- `Real.log` is integrable under `betaMeasure a b` for `0 < a, 0 < b`. -/
theorem integrable_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable Real.log (betaMeasure a b) := by
  simpa using integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_log_beta ha hb) 1

/-- `(Real.log ·) ^ 2` is integrable under `betaMeasure a b` for `0 < a, 0 < b`. -/
theorem integrable_log_sq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x => (Real.log x) ^ 2) (betaMeasure a b) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_log_beta ha hb) 2

/-- First logarithmic moment of `betaMeasure a b`: `∫ x, log x = ψ(a) - ψ(a + b)`. -/
theorem integral_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, Real.log x ∂betaMeasure a b = Real.digamma a - Real.digamma (a + b) := by
  have hprob : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h0 := deriv_cgf_zero (zero_mem_interior_integrableExpSet_log_beta ha hb)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, div_one] at h0
  rw [← h0, (cgf_log_betaMeasure_eventuallyEq ha hb).deriv_eq]
  simpa using (hasDerivAt_log_beta_cgf_model (a := a) (b := b) (t := 0) (by linarith) hb).deriv

/-- Second logarithmic moment of `betaMeasure a b`:
`∫ x, (log x)^2 = ψ'(a) - ψ'(a + b) + (ψ(a) - ψ(a + b))^2`. -/
theorem integral_log_sq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, (Real.log x) ^ 2 ∂betaMeasure a b =
      Real.polygamma 1 a - Real.polygamma 1 (a + b) +
        (Real.digamma a - Real.digamma (a + b)) ^ 2 := by
  have hprob : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h2 := iteratedDeriv_two_cgf (zero_mem_interior_integrableExpSet_log_beta ha hb)
  have h0 := deriv_cgf_zero (zero_mem_interior_integrableExpSet_log_beta ha hb)
  simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero, measureReal_def, measure_univ,
    ENNReal.toReal_one, div_one] at h2 h0
  rw [h0, integral_log_betaMeasure ha hb] at h2
  have hd_ev : deriv (cgf Real.log (betaMeasure a b)) =ᶠ[𝓝 0]
      fun t => Real.digamma (a + t) - Real.digamma (a + b + t) := by
    filter_upwards [eventually_eventually_nhds.mpr (cgf_log_betaMeasure_eventuallyEq ha hb),
      isOpen_Ioi.mem_nhds (neg_lt_zero.mpr ha)] with t ht_ev ht_mem
    have ht_ev' : cgf Real.log (betaMeasure a b) =ᶠ[𝓝 t] _ := ht_ev
    rw [ht_ev'.deriv_eq]
    exact (hasDerivAt_log_beta_cgf_model (b := b) (by linarith [Set.mem_Ioi.mp ht_mem]) hb).deriv
  have hasDeriv_dig {c : ℝ} (hc : 0 < c) :
      HasDerivAt (fun t => Real.digamma (c + t)) (Real.polygamma 1 c) 0 := by
    have hd := (Real.differentiableAt_polygamma 0 fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith : DifferentiableAt ℝ (Real.polygamma 0) c).hasDerivAt
    rw [funext Real.polygamma_zero, ← Real.polygamma_one] at hd
    have hlin : HasDerivAt (fun t : ℝ => c + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add c
    have hd' : HasDerivAt Real.digamma (Real.polygamma 1 (c + 0)) (c + 0) := by
      simpa [add_zero] using hd
    convert hd'.comp 0 hlin using 1
    · rfl
    · simp [add_zero]
  have hd2 : iteratedDeriv 2 (cgf Real.log (betaMeasure a b)) 0 =
      Real.polygamma 1 a - Real.polygamma 1 (a + b) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq]
    exact ((hasDeriv_dig ha).sub (hasDeriv_dig (add_pos ha hb))).deriv
  linarith

private lemma integrable_id_mul_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun s => s * Real.log s) (betaMeasure a b) := by
  rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb]
  have hnext : Integrable (fun s => betaPDFReal (a + 1) b s * Real.log s) volume :=
    (TauCeti.Probability.integrable_betaMeasure_iff (by linarith) hb).mp
      (integrable_log_betaMeasure (by linarith) hb)
  have hfun : (fun s => betaPDFReal a b s • (s * Real.log s)) =
      fun s => (a / (a + b)) * (betaPDFReal (a + 1) b s * Real.log s) := by
    funext s
    rw [TauCeti.Probability.betaPDFReal_add_one_left ha.ne' (by linarith), smul_eq_mul]
    field_simp
  rw [hfun]
  exact hnext.const_mul _

private lemma integral_id_mul_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s, s * Real.log s ∂betaMeasure a b =
      (a / (a + b)) * (Real.digamma (a + 1) - Real.digamma (a + 1 + b)) := by
  rw [TauCeti.Probability.integral_betaMeasure_eq ha hb]
  have hfun : (fun s => betaPDFReal a b s • (s * Real.log s)) =
      fun s => (a / (a + b)) * (betaPDFReal (a + 1) b s • Real.log s) := by
    funext s
    rw [TauCeti.Probability.betaPDFReal_add_one_left ha.ne' (by linarith), smul_eq_mul, smul_eq_mul]
    field_simp
  rw [hfun, integral_const_mul, ← TauCeti.Probability.integral_betaMeasure_eq (by linarith) hb,
    integral_log_betaMeasure (by linarith) hb]

private lemma integral_one_sub_mul_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s, (1 - s) * Real.log s ∂betaMeasure a b =
      (b / (a + b)) * (Real.digamma a - Real.digamma (a + b + 1)) := by
  have hsub : (fun s => (1 - s) * Real.log s) = fun s => Real.log s - s * Real.log s := by
    funext s; ring
  rw [hsub,
    integral_sub (integrable_log_betaMeasure ha hb) (integrable_id_mul_log_betaMeasure ha hb),
    integral_log_betaMeasure ha hb, integral_id_mul_log_betaMeasure ha hb,
    Real.digamma_apply_add_one fun m => by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith,
    show a + 1 + b = a + b + 1 by ring,
    Real.digamma_apply_add_one fun m => by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith]
  field_simp
  ring

end BetaLogMoments

section PartIII

private lemma sphereDirection_smul_pos_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Metric.sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (x : E) :
    TauCeti.sphereDirection e (c • x) = TauCeti.sphereDirection e x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxpos : 0 < c * ‖x‖ := mul_pos hc (norm_pos_iff.mpr hx)
    conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e x, smul_smul]
    exact TauCeti.sphereDirection_smul_of_pos e hxpos (TauCeti.sphereDirection e x)

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma map_sphereDirection_prod_beta_multivariateTMeasure [Nonempty α] {ν : ℝ}
    (hν : 0 < ν) (e : Metric.sphere (0 : EuclideanSpace ℝ α) 1) :
    (TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) 1 ν).map
        (fun x => ((1 + ‖x‖ ^ 2 / ν)⁻¹, TauCeti.sphereDirection e x)) =
      (betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ α)) := by
  let E := EuclideanSpace ℝ α
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hfin : Module.finrank ℝ E = Fintype.card α := finrank_euclideanSpace
  have hprob_nu : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν.le
  have hprob_chi : IsProbabilityMeasure
      (TauCeti.Probability.chiMeasure (Fintype.card α : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hprob_U : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) := by
    have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
    infer_instance
  have hGauss : ((stdGaussian E).map fun z => (TauCeti.sphereDirection e z, ‖z‖ ^ 2)) =
      (TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.chiSquaredMeasure (Fintype.card α)) := by
    have hdir := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
    rw [hfin] at hdir
    have hsq := congrArg (Measure.map (Prod.map id (fun r : ℝ => r ^ 2))) hdir
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      TauCeti.Probability.chiMeasure_map_sq zero_lt_one] at hsq
    simpa [Function.comp_def, Prod.map, id_eq] using hsq
  have hprod3 : (((stdGaussian E).prod (TauCeti.Probability.chiSquaredMeasure ν)).map
      fun zv : E × ℝ => ((TauCeti.sphereDirection e zv.1, ‖zv.1‖ ^ 2), zv.2)) =
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (ProbabilityTheory.gammaMeasure ((Fintype.card α : ℝ) / 2) (1 / 2))).prod
        (ProbabilityTheory.gammaMeasure (ν / 2) (1 / 2)) := by
    rw [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos,
      ← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hν, ← hGauss,
      ← Measure.map_id (μ := TauCeti.Probability.chiSquaredMeasure ν),
      Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    rfl
  have hbeta := Measure.map_prod_prod_gammaMeasure_div_add
    (TauCeti.Probability.uniformSphereMeasure E) (half_pos hν) (half_pos hd_pos) one_half_pos
  rw [← hprod3, Measure.map_map (by fun_prop) (by fun_prop)] at hbeta
  rw [TauCeti.Probability.multivariateTMeasure_of_posSemidef 0 hν Matrix.PosSemidef.one,
    multivariateGaussian_zero_one, Measure.map_map (by fun_prop) (by fun_prop), ← hbeta]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (TauCeti.Probability.ae_pos_chiSquaredMeasure hν)] with zv hv
  have hsc : 0 < √(ν / zv.2) := Real.sqrt_pos.mpr (div_pos hν hv)
  simp only [Function.comp_apply, zero_add, norm_smul, Real.norm_of_nonneg hsc.le, mul_pow,
    Real.sq_sqrt (div_pos hν hv).le, sphereDirection_smul_pos_all e hsc zv.1]
  refine Prod.ext ?_ rfl
  field_simp

private lemma map_s_beta_multivariateTMeasure [Nonempty α] {ν : ℝ} (hν : 0 < ν) :
    (TauCeti.Probability.multivariateTMeasure (0 : EuclideanSpace ℝ α) 1 ν).map
        (fun x => (1 + ‖x‖ ^ 2 / ν)⁻¹) =
      betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2) := by
  let i₀ : α := Classical.arbitrary α
  let e : Metric.sphere (0 : EuclideanSpace ℝ α) 1 :=
    ⟨EuclideanSpace.single i₀ 1, by simp [PiLp.norm_single]⟩
  have hnt : Nontrivial (EuclideanSpace ℝ α) := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ α)) := inferInstance
  have h := congrArg (Measure.map Prod.fst)
    (map_sphereDirection_prod_beta_multivariateTMeasure hν e)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod] at h
  simpa [Function.comp_def] using h

private lemma integrable_comp_s_of_beta {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_int : ∀ [Nonempty α],
      Integrable f (betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2))) :
    Integrable (fun x : EuclideanSpace ℝ α => f ((1 + ‖x‖ ^ 2 / ν)⁻¹))
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · have hsub : Subsingleton (EuclideanSpace ℝ α) := inferInstance
    have hprob := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
      (0 : EuclideanSpace ℝ α) hν Matrix.PosSemidef.one
    refine Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable |f 1|
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Subsingleton.elim x 0]; simp
  · change Integrable (f ∘ fun x : EuclideanSpace ℝ α => (1 + ‖x‖ ^ 2 / ν)⁻¹)
      (TauCeti.Probability.multivariateTMeasure 0 1 ν)
    rw [← integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
      map_s_beta_multivariateTMeasure hν]
    exact hf_int

private lemma integral_comp_s_of_beta [Nonempty α] {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x : EuclideanSpace ℝ α, f ((1 + ‖x‖ ^ 2 / ν)⁻¹)
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      ∫ s, f s ∂betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2) := by
  rw [← integral_map (φ := fun x : EuclideanSpace ℝ α => (1 + ‖x‖ ^ 2 / ν)⁻¹)
    (by fun_prop) hf.aestronglyMeasurable, map_s_beta_multivariateTMeasure hν]

private lemma integral_zero_of_isEmpty [IsEmpty α] {ν : ℝ} (f : EuclideanSpace ℝ α → ℝ)
    (hf0 : f 0 = 0) :
    ∫ x : EuclideanSpace ℝ α, f x ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) = 0 := by
  have hsub : Subsingleton (EuclideanSpace ℝ α) := inferInstance
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
    rw [Subsingleton.elim x 0, hf0]; rfl)

omit [DecidableEq α] in
private lemma tWeight_mul_log_eq_s {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ α) :
    tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν) =
      -((ν + Fintype.card α) / ν) * ((1 + ‖x‖ ^ 2 / ν)⁻¹ * Real.log ((1 + ‖x‖ ^ 2 / ν)⁻¹)) := by
  rw [tWeight_def, Real.log_inv]
  have h1q : 0 < 1 + ‖x‖ ^ 2 / ν := by positivity
  have hwn : (ν + Fintype.card α) / (ν + ‖x‖ ^ 2) =
      ((ν + Fintype.card α) / ν) * (1 + ‖x‖ ^ 2 / ν)⁻¹ := by
    field_simp
  rw [hwn]; ring

/-- Lemma `lem:qHomogeneous` (iii), part 1: integrability of `W * log (1 + ‖x‖^2 / ν)`. -/
theorem integrable_tWeight_mul_log_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun x : EuclideanSpace ℝ α => tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν))
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  simp_rw [tWeight_mul_log_eq_s hν]
  exact (integrable_comp_s_of_beta hν (f := fun s => s * Real.log s) (by fun_prop)
    (integrable_id_mul_log_betaMeasure (half_pos hν) (by positivity))).const_mul _

/-- Lemma `lem:qHomogeneous` (iii), part 1:
`E[W log (1 + X'X/ν)] = ψ((ν+n)/2 + 1) - ψ(ν/2 + 1)`. -/
theorem integral_tWeight_mul_log_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    ∫ x : EuclideanSpace ℝ α, tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν)
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      Real.digamma ((ν + Fintype.card α) / 2 + 1) - Real.digamma (ν / 2 + 1) := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · rw [integral_zero_of_isEmpty _ (by simp), Fintype.card_eq_zero]
    simp
  · simp_rw [tWeight_mul_log_eq_s hν, integral_const_mul]
    rw [integral_comp_s_of_beta hν (f := fun s => s * Real.log s) (by fun_prop),
      integral_id_mul_log_betaMeasure (half_pos hν) (by positivity),
      show ν / 2 + 1 + (Fintype.card α : ℝ) / 2 = (ν + Fintype.card α) / 2 + 1 by ring]
    field_simp
    ring

/-- Lemma `lem:qHomogeneous` (iii), part 3: integrability of `log (1 + ‖x‖^2 / ν)`. -/
theorem integrable_log_one_add_norm_sq_div_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun x : EuclideanSpace ℝ α => Real.log (1 + ‖x‖ ^ 2 / ν))
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  have heq : (fun x : EuclideanSpace ℝ α => Real.log (1 + ‖x‖ ^ 2 / ν)) =
      fun x => -Real.log ((1 + ‖x‖ ^ 2 / ν)⁻¹) := by funext x; rw [Real.log_inv, neg_neg]
  rw [heq]
  exact (integrable_comp_s_of_beta hν (f := Real.log) (by fun_prop)
    (integrable_log_betaMeasure (half_pos hν) (by positivity))).neg

/-- Lemma `lem:qHomogeneous` (iii), part 3: `E[log (1 + X'X/ν)] = ψ((ν+n)/2) - ψ(ν/2)`. -/
theorem integral_log_one_add_norm_sq_div_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    ∫ x : EuclideanSpace ℝ α, Real.log (1 + ‖x‖ ^ 2 / ν)
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      Real.digamma ((ν + Fintype.card α) / 2) - Real.digamma (ν / 2) := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · rw [integral_zero_of_isEmpty _ (by simp), Fintype.card_eq_zero]
    simp
  · have heq : (fun x : EuclideanSpace ℝ α => Real.log (1 + ‖x‖ ^ 2 / ν)) =
        fun x => -Real.log ((1 + ‖x‖ ^ 2 / ν)⁻¹) := by funext x; rw [Real.log_inv, neg_neg]
    rw [heq, integral_neg, integral_comp_s_of_beta hν (f := Real.log) (by fun_prop),
      integral_log_betaMeasure (half_pos hν) (by positivity),
      show ν / 2 + (Fintype.card α : ℝ) / 2 = (ν + Fintype.card α) / 2 by ring]
    ring

/-- Lemma `lem:qHomogeneous` (iii), part 4: integrability of `(log (1 + ‖x‖^2 / ν))^2`. -/
theorem integrable_log_one_add_norm_sq_div_sq_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun x : EuclideanSpace ℝ α => (Real.log (1 + ‖x‖ ^ 2 / ν)) ^ 2)
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  have heq : (fun x : EuclideanSpace ℝ α => (Real.log (1 + ‖x‖ ^ 2 / ν)) ^ 2) =
      fun x => (Real.log ((1 + ‖x‖ ^ 2 / ν)⁻¹)) ^ 2 := by funext x; rw [Real.log_inv, neg_sq]
  rw [heq]
  exact integrable_comp_s_of_beta hν (f := fun s => (Real.log s) ^ 2) (by fun_prop)
    (integrable_log_sq_betaMeasure (half_pos hν) (by positivity))

/-- Lemma `lem:qHomogeneous` (iii), part 4:
`E[log^2 (1 + X'X/ν)] = ψ'(ν/2) - ψ'((ν+n)/2) + (ψ((ν+n)/2) - ψ(ν/2))^2`. -/
theorem integral_log_one_add_norm_sq_div_sq_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    ∫ x : EuclideanSpace ℝ α, (Real.log (1 + ‖x‖ ^ 2 / ν)) ^ 2
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      Real.polygamma 1 (ν / 2) - Real.polygamma 1 ((ν + Fintype.card α) / 2) +
        (Real.digamma ((ν + Fintype.card α) / 2) - Real.digamma (ν / 2)) ^ 2 := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · rw [integral_zero_of_isEmpty _ (by simp), Fintype.card_eq_zero]
    simp
  · have heq : (fun x : EuclideanSpace ℝ α => (Real.log (1 + ‖x‖ ^ 2 / ν)) ^ 2) =
        fun x => (Real.log ((1 + ‖x‖ ^ 2 / ν)⁻¹)) ^ 2 := by funext x; rw [Real.log_inv, neg_sq]
    rw [heq, integral_comp_s_of_beta hν (f := fun s => (Real.log s) ^ 2) (by fun_prop),
      integral_log_sq_betaMeasure (half_pos hν) (by positivity),
      show ν / 2 + (Fintype.card α : ℝ) / 2 = (ν + Fintype.card α) / 2 by ring]
    ring

omit [DecidableEq α] in
private lemma tWeight_mul_log_mul_coord_eq_prod {ν : ℝ} (hν : 0 < ν)
    (e : Metric.sphere (0 : EuclideanSpace ℝ α) 1) (i j : α) :
    (fun x : EuclideanSpace ℝ α => tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν) * (x i * x j)) =
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
        (-(ν + Fintype.card α) * ((1 - p.1) * Real.log p.1)) *
          ((p.2 : EuclideanSpace ℝ α) i * (p.2 : EuclideanSpace ℝ α) j)) ∘
        fun x => ((1 + ‖x‖ ^ 2 / ν)⁻¹, TauCeti.sphereDirection e x) := by
  funext x
  have h1q : 0 < 1 + ‖x‖ ^ 2 / ν := by positivity
  have h1s : 1 - (1 + ‖x‖ ^ 2 / ν)⁻¹ = (‖x‖ ^ 2 / ν) * (1 + ‖x‖ ^ 2 / ν)⁻¹ := by
    field_simp; ring
  have hcoord (k : α) : x k = ‖x‖ * (TauCeti.sphereDirection e x : EuclideanSpace ℝ α) k := by
    have h := congrArg (fun v : EuclideanSpace ℝ α => v k) (TauCeti.norm_smul_sphereDirection e x)
    rw [PiLp.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hwn : (ν + Fintype.card α) / (ν + ‖x‖ ^ 2) =
      ((ν + Fintype.card α) / ν) * (1 + ‖x‖ ^ 2 / ν)⁻¹ := by field_simp
  simp only [Function.comp_apply]
  rw [tWeight_def, hcoord i, hcoord j, h1s, Real.log_inv, hwn]
  ring

omit [DecidableEq α] in
private lemma measurable_tWeight_beta_sphere_prod (ν : ℝ) (i j : α) :
    Measurable fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
      (-(ν + Fintype.card α) * ((1 - p.1) * Real.log p.1)) *
        ((p.2 : EuclideanSpace ℝ α) i * (p.2 : EuclideanSpace ℝ α) j) := by
  have hm (k : α) : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
      (u : EuclideanSpace ℝ α) k :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val).measurable
  exact (by fun_prop : Measurable fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
      -(ν + Fintype.card α) * ((1 - p.1) * Real.log p.1)).mul
    (((hm i).comp measurable_snd).mul ((hm j).comp measurable_snd))

omit [DecidableEq α] in
private lemma memLp_sphere_coord (k : α) :
    MemLp (fun u : Metric.sphere (0 : EuclideanSpace ℝ α) 1 => (u : EuclideanSpace ℝ α) k) 2
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ α)) := by
  classical
  have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ α) 1 => (u : EuclideanSpace ℝ α) k) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
        ⟪EuclideanSpace.single k (1 : ℝ), (u : EuclideanSpace ℝ α)⟫ := by
    funext u; simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact (TauCeti.Probability.memLp_coe_uniformSphereMeasure 2).const_inner _

/-- Lemma `lem:qHomogeneous` (iii), part 2 (coordinatewise): integrability of
`W * log (1 + ‖x‖^2 / ν) * (x i * x j)`. -/
theorem integrable_tWeight_mul_log_mul_coord_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) (i j : α) :
    Integrable
      (fun x : EuclideanSpace ℝ α => tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν) * (x i * x j))
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  have hNE : Nonempty α := ⟨i⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ α) 1 :=
    ⟨EuclideanSpace.single i 1, by simp [PiLp.norm_single]⟩
  rw [tWeight_mul_log_mul_coord_eq_prod hν e i j,
    ← integrable_map_measure (measurable_tWeight_beta_sphere_prod ν i j).aestronglyMeasurable
      (by fun_prop),
    map_sphereDirection_prod_beta_multivariateTMeasure hν e]
  have hbeta : Integrable (fun s : ℝ => -(ν + Fintype.card α) * ((1 - s) * Real.log s))
      (betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2)) := by
    have hb : (0 : ℝ) < (Fintype.card α : ℝ) / 2 := by positivity
    have hint := (integrable_log_betaMeasure (half_pos hν) hb).sub
      (integrable_id_mul_log_betaMeasure (half_pos hν) hb)
    exact (hint.congr (Filter.Eventually.of_forall fun s => by
      rw [Pi.sub_apply]; ring)).const_mul (-(ν + Fintype.card α))
  exact hbeta.mul_prod ((memLp_sphere_coord i).integrable_mul (memLp_sphere_coord j))

/-- Lemma `lem:qHomogeneous` (iii), part 2 (coordinatewise):
`E[W log (1 + ‖X‖^2/ν) X_i X_j] = (ψ((ν+n)/2 + 1) - ψ(ν/2)) δ_{ij}`. -/
theorem integral_tWeight_mul_log_mul_coord_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) (i j : α) :
    ∫ x : EuclideanSpace ℝ α, tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν) * (x i * x j)
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      (Real.digamma ((ν + Fintype.card α) / 2 + 1) - Real.digamma (ν / 2)) *
        if i = j then 1 else 0 := by
  have hNE : Nonempty α := ⟨i⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ α) 1 :=
    ⟨EuclideanSpace.single i 1, by simp [PiLp.norm_single]⟩
  have : IsProbabilityMeasure (betaMeasure (ν / 2) ((Fintype.card α : ℝ) / 2)) :=
    isProbabilityMeasureBeta (half_pos hν) (by positivity)
  rw [tWeight_mul_log_mul_coord_eq_prod hν e i j, Function.comp_def]
  rw [← integral_map (φ := fun x : EuclideanSpace ℝ α =>
      ((1 + ‖x‖ ^ 2 / ν)⁻¹, TauCeti.sphereDirection e x)) (by fun_prop)
      (measurable_tWeight_beta_sphere_prod ν i j).aestronglyMeasurable,
    map_sphereDirection_prod_beta_multivariateTMeasure hν e,
    integral_prod_mul
      (f := fun s : ℝ => -(ν + Fintype.card α) * ((1 - s) * Real.log s))
      (g := fun u : Metric.sphere (0 : EuclideanSpace ℝ α) 1 =>
        (u : EuclideanSpace ℝ α) i * (u : EuclideanSpace ℝ α) j),
    integral_const_mul, integral_one_sub_mul_log_betaMeasure (half_pos hν) (by positivity)]
  have hsphere : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ α) 1,
      (u : EuclideanSpace ℝ α) i * (u : EuclideanSpace ℝ α) j
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ α))) =
      (if i = j then (1 : ℝ) else 0) / Fintype.card α := by
    have hpt (k : α) (u : Metric.sphere (0 : EuclideanSpace ℝ α) 1) :
        (u : EuclideanSpace ℝ α) k =
          ⟪EuclideanSpace.single k (1 : ℝ), (u : EuclideanSpace ℝ α)⟫ := by
      simp [EuclideanSpace.inner_single_left]
    simp_rw [hpt i, hpt j, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      finrank_euclideanSpace, EuclideanSpace.inner_single_left,
      PiLp.single_apply, eq_comm]
    simp
  rw [hsphere]
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hνn : ν + Fintype.card α ≠ 0 := by positivity
  rw [show ν / 2 + (Fintype.card α : ℝ) / 2 + 1 = (ν + Fintype.card α) / 2 + 1 by ring]
  field_simp
  ring

/-- Lemma `lem:qHomogeneous` (iii), part 2 (vectorized $\mathrm{vec}(XX')$ form):
integrability of $(W \log(1 + \|X\|^2/\nu))\,\mathrm{vec}(XX')$. -/
theorem integrable_tWeight_mul_log_smul_vec_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    Integrable
      (fun x : EuclideanSpace ℝ α =>
        (tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν)) •
          WithLp.toLp 2 (fun p : α × α => x p.1 * x p.2))
      (TauCeti.Probability.multivariateTMeasure 0 1 ν) := by
  rw [← memLp_one_iff_integrable, memLp_piLp_iff]
  intro p
  rw [memLp_one_iff_integrable]
  simpa [PiLp.smul_apply, smul_eq_mul] using
    integrable_tWeight_mul_log_mul_coord_multivariateTMeasure (α := α) hν p.1 p.2

/-- Lemma `lem:qHomogeneous` (iii), part 2 (vectorized $\mathrm{vec}(XX')$ form):
`E[W log (1 + ‖X‖^2/ν) vec(X X')] = (ψ((ν+n)/2 + 1) - ψ(ν/2)) vec(I_n)`. -/
theorem integral_tWeight_mul_log_smul_vec_multivariateTMeasure {ν : ℝ} (hν : 0 < ν) :
    ∫ x : EuclideanSpace ℝ α,
        (tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν)) •
          WithLp.toLp 2 (fun p : α × α => x p.1 * x p.2)
        ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν) =
      (Real.digamma ((ν + Fintype.card α) / 2 + 1) - Real.digamma (ν / 2)) •
        WithLp.toLp 2 (fun p : α × α => if p.1 = p.2 then (1 : ℝ) else 0) := by
  ext p
  have hint := integrable_tWeight_mul_log_smul_vec_multivariateTMeasure (α := α) hν
  have heval := eval_integral_piLp
    (fun q => (memLp_piLp_iff.mp (memLp_one_iff_integrable.mpr hint) q |>
      memLp_one_iff_integrable.mp)) p
  change (∫ x : EuclideanSpace ℝ α, (tWeight ν x * Real.log (1 + ‖x‖ ^ 2 / ν)) •
      WithLp.toLp 2 (fun p : α × α => x p.1 * x p.2)
      ∂(TauCeti.Probability.multivariateTMeasure 0 1 ν)) p = _
  rw [heval]
  simpa [PiLp.smul_apply, smul_eq_mul] using
    integral_tWeight_mul_log_mul_coord_multivariateTMeasure (α := α) hν p.1 p.2

end PartIII

/-! ### 4. Cluster Transport Corollaries under `convTBaseMeasure` -/

section ClusterTransport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

private lemma map_cluster_convTBaseMeasure_coe {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) :
    (convTBaseMeasure ι ν).map (fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) =
      TauCeti.Probability.multivariateTMeasure 0 1 r := by
  rw [map_cluster_convTBaseMeasure ι hν k, hνk, tOrGaussianMeasure_coe]

private lemma integrable_cluster_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) {f : EuclideanSpace ℝ (ι k) → ℝ}
    (hf : Integrable f (TauCeti.Probability.multivariateTMeasure 0 1 r)) :
    Integrable (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)) (convTBaseMeasure ι ν) := by
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) (convTBaseMeasure ι ν) :=
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [← map_cluster_convTBaseMeasure_coe ι hν k hνk] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hm).mp hf

private lemma integral_cluster_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) {f : EuclideanSpace ℝ (ι k) → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.multivariateTMeasure 0 1 r)) :
    ∫ x, f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ∂(convTBaseMeasure ι ν) =
      ∫ y, f y ∂(TauCeti.Probability.multivariateTMeasure 0 1 r) := by
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x) (convTBaseMeasure ι ν) :=
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [← map_cluster_convTBaseMeasure_coe ι hν k hνk] at hf ⊢
  exact (integral_map hm hf).symm

/-- Cluster transport of `lem:qHomogeneous` (ii) under `convTBaseMeasure`. -/
theorem integrable_convTWeight_rpow_mul_homogeneous_convTBaseMeasure {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) (k : κ) {r p q : ℝ} (hνk : ν k = (r : WithTop ℝ))
    (hp : -r < p) (hq : q < r + p) {g : EuclideanSpace ℝ (ι k) → ℝ}
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ q * g x)
    (hg_int : Integrable g (multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ))) :
    Integrable
      (fun x => convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
        g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x))
      (convTBaseMeasure ι ν) := by
  have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
  simp_rw [convTWeight_eq_tWeight]
  exact integrable_cluster_convTBaseMeasure ι hν k hνk
    (integrable_tWeight_rpow_mul_homogeneous_multivariateTMeasure hr hp hq hg_hom hg_int)

/-- Cluster transport of `lem:qHomogeneous` (ii) expectation identity under `convTBaseMeasure`. -/
theorem integral_convTWeight_rpow_mul_homogeneous_convTBaseMeasure {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) (k : κ) {r p q : ℝ} (hνk : ν k = (r : WithTop ℝ))
    (hp : -r < p) (hq : q < r + p) {g : EuclideanSpace ℝ (ι k) → ℝ}
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ q * g x)
    (hg_int : Integrable g (multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ))) :
    ∫ x, convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ^ (p / 2) *
        g ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) ∂(convTBaseMeasure ι ν) =
      zetaPQ r (Fintype.card (ι k)) p q *
        ∫ z, g z ∂(multivariateGaussian 0 (1 : Matrix (ι k) (ι k) ℝ)) := by
  have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
  simp_rw [convTWeight_eq_tWeight]
  rw [integral_cluster_convTBaseMeasure ι hν k hνk
    (integrable_tWeight_rpow_mul_homogeneous_multivariateTMeasure hr hp hq hg_hom
      hg_int).aestronglyMeasurable]
  exact integral_tWeight_rpow_mul_homogeneous_multivariateTMeasure hr hp hq hg_hom hg_int

/-- Cluster transport of `lem:qHomogeneous` (iii) part 1 under `convTBaseMeasure`. -/
theorem integral_convTWeight_mul_log_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) :
    Integrable
        (fun x => convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r))
        (convTBaseMeasure ι ν) ∧
      ∫ x, convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r)
          ∂(convTBaseMeasure ι ν) =
        Real.digamma ((r + Fintype.card (ι k)) / 2 + 1) - Real.digamma (r / 2 + 1) := by
  have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
  simp_rw [convTWeight_eq_tWeight]
  have hint := integrable_tWeight_mul_log_multivariateTMeasure (α := ι k) hr
  refine ⟨integrable_cluster_convTBaseMeasure ι hν k hνk hint, ?_⟩
  rw [integral_cluster_convTBaseMeasure ι hν k hνk hint.aestronglyMeasurable]
  exact integral_tWeight_mul_log_multivariateTMeasure hr

/-- Cluster transport of `lem:qHomogeneous` (iii) part 2 (coordinatewise) under
`convTBaseMeasure`. -/
theorem integral_convTWeight_mul_log_mul_coord_convTBaseMeasure {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) (i j : ι k) :
    Integrable
        (fun x => convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x i * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x j))
        (convTBaseMeasure ι ν) ∧
      ∫ x, convTWeight ι r ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
          Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r) *
          ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x i * (eBlock (ι := ι) k)ᵀ.toEuclideanLin x j)
          ∂(convTBaseMeasure ι ν) =
        (Real.digamma ((r + Fintype.card (ι k)) / 2 + 1) - Real.digamma (r / 2)) *
          if i = j then 1 else 0 := by
  have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
  simp_rw [convTWeight_eq_tWeight]
  have hint := integrable_tWeight_mul_log_mul_coord_multivariateTMeasure (α := ι k) hr i j
  refine ⟨integrable_cluster_convTBaseMeasure ι hν k hνk hint, ?_⟩
  rw [integral_cluster_convTBaseMeasure ι hν k hνk hint.aestronglyMeasurable]
  exact integral_tWeight_mul_log_mul_coord_multivariateTMeasure hr i j

/-- Cluster transport of `lem:qHomogeneous` (iii) parts 3 and 4 under `convTBaseMeasure`. -/
theorem integral_log_one_add_cluster_norm_sq_div_convTBaseMeasure {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) (k : κ) {r : ℝ} (hνk : ν k = (r : WithTop ℝ)) :
    Integrable
        (fun x => Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r))
        (convTBaseMeasure ι ν) ∧
      ∫ x, Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r)
          ∂(convTBaseMeasure ι ν) =
        Real.digamma ((r + Fintype.card (ι k)) / 2) - Real.digamma (r / 2) ∧
      Integrable
        (fun x => (Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r)) ^ 2)
        (convTBaseMeasure ι ν) ∧
      ∫ x, (Real.log (1 + ‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin x‖ ^ 2 / r)) ^ 2
          ∂(convTBaseMeasure ι ν) =
        Real.polygamma 1 (r / 2) - Real.polygamma 1 ((r + Fintype.card (ι k)) / 2) +
          (Real.digamma ((r + Fintype.card (ι k)) / 2) - Real.digamma (r / 2)) ^ 2 := by
  have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
  have hint1 := integrable_log_one_add_norm_sq_div_multivariateTMeasure (α := ι k) hr
  have hint2 := integrable_log_one_add_norm_sq_div_sq_multivariateTMeasure (α := ι k) hr
  refine ⟨integrable_cluster_convTBaseMeasure ι hν k hνk hint1, ?_,
    integrable_cluster_convTBaseMeasure ι hν k hνk hint2, ?_⟩
  · rw [integral_cluster_convTBaseMeasure ι hν k hνk hint1.aestronglyMeasurable]
    exact integral_log_one_add_norm_sq_div_multivariateTMeasure hr
  · rw [integral_cluster_convTBaseMeasure ι hν k hνk hint2.aestronglyMeasurable]
    exact integral_log_one_add_norm_sq_div_sq_multivariateTMeasure hr

end ClusterTransport

end Papers.arxiv_2404_00864

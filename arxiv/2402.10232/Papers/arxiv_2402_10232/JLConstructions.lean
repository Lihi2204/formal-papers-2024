module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import Papers.arxiv_2402_10232.JLUnitSparse
public import Papers.arxiv_2402_10232.JLGaussianBernstein

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Johnson–Lindenstrauss Constructions for `arXiv:2402.10232v1`

Umbrella module re-exporting `JLUnitSparse` and `JLGaussianBernstein` and formalizing the
distributional Johnson–Lindenstrauss existence lemma (`lem:djl`) and concrete non-vacuity
witnesses in Yingru Li, *"Simple, unified analysis of Johnson-Lindenstrauss with applications"*
(`arXiv:2402.10232v1`):

1. **Unified unit-norm and sparse JL (`JLUnitSparse`)**: `prop:djl-unit-norm` and
   `prop:djl-sparse-jl` (including two-sided $\Theta(\cdot)$ bounds).
2. **Gaussian and Bernstein sub-Gaussian JL (`JLGaussianBernstein`)**: `prop:djl-gaussian`,
   `def:bernstein` remarks (Gaussian, spherical, and binary-coin specializations), and
   Gaussian / zero-matrix witnesses.
3. **JL lemma (`lem:djl`) and witnesses**: `jl_lemma_existence`,
   `binaryJLMatrixMeasure_witness_768_4`, `sphericalJLMatrixMeasure_witness_768_4`, and
   `sparseJLMatrixMeasure_witness_34611200_8320_4`.

## Source correspondence
* `sections/intro.tex`: `\label{lem:djl}`.
* `sections/jl.tex`: `\label{prop:djl-unit-norm}`,
  `\label{prop:djl-sparse-jl}`, `\label{prop:djl-gaussian}`, `\label{def:bernstein}` remarks.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Finset

namespace Papers.arxiv_2402_10232

/-! ### Johnson–Lindenstrauss Lemma (`lem:djl`) and Non-Vacuity Witnesses -/

section JLLemmaAndWitnesses

/-- **Distributional Johnson–Lindenstrauss lemma (`lem:djl`)**:
for any `n : ℕ` and `0 < ε, δ < 1 / 2`, there exist `m ≤ ⌈128 * ε⁻¹ ^ 2 * log (1 / δ)⌉₊` and a
probability measure `D` on `Matrix (Fin m) (Fin n) ℝ` satisfying `IsGeometryPreserving D ε δ`. -/
theorem jl_lemma_existence (n : ℕ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (m : ℕ) (D : Measure (Matrix (Fin m) (Fin n) ℝ)),
      m ≤ Nat.ceil (128 * ε⁻¹ ^ 2 * Real.log (1 / δ)) ∧ IsGeometryPreserving D ε δ := by
  let m : ℕ := Nat.ceil (64 * ε⁻¹ ^ 2 * Real.log (2 / δ))
  have hlog2 : Real.log 2 < Real.log (1 / δ) :=
    Real.log_lt_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by linarith))
  have hlog_eq : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
  have hle : 64 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ 128 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
    rw [hlog_eq]; have : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _; nlinarith
  exact ⟨m, binaryJLMatrixMeasure m n, Nat.ceil_mono hle,
    binaryJLMatrixMeasure_isGeometryPreserving hε0 (by linarith) hδ0 (by linarith) (Nat.le_ceil _)⟩

private lemma log_eight_lt_three : Real.log (2 / (1 / 4 : ℝ)) < 3 := by
  rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ < (Real.exp 1) ^ 3 := by gcongr
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Concrete binary-coin JL witness** at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4`, `m = 768`. -/
theorem binaryJLMatrixMeasure_witness_768_4 :
    IsGeometryPreserving (binaryJLMatrixMeasure 768 4) (1 / 2) (1 / 4) :=
  binaryJLMatrixMeasure_isGeometryPreserving (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := log_eight_lt_three; norm_num; linarith)

/-- **Concrete spherical JL witness** at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4`, `m = 768`. -/
theorem sphericalJLMatrixMeasure_witness_768_4 :
    IsGeometryPreserving (sphericalJLMatrixMeasure 768 4) (1 / 2) (1 / 4) :=
  sphericalJLMatrixMeasure_isGeometryPreserving (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by have := log_eight_lt_three; norm_num; linarith)

/-- **Concrete sparse JL witness** at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4`, `s = 8320`,
`m = 34611200`. -/
theorem sparseJLMatrixMeasure_witness_34611200_8320_4 :
    IsGeometryPreserving (sparseJLMatrixMeasure 34611200 8320 4) (1 / 2) (1 / 4) := by
  have hq : max 1 ⌈Real.log (1 / (1 / 4 : ℝ))⌉₊ = 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
    have h1 : 1 < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <|
      (show (4 : ℝ) = 2 ^ 2 by norm_num) ▸
        (pow_lt_pow_left₀ he (by positivity) (by norm_num)).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
    have hceil : ⌈Real.log 4⌉₊ = 2 := le_antisymm (Nat.ceil_le.mpr (by norm_num; exact h2.le))
      (Nat.lt_ceil.mpr (by norm_num; exact h1))
    simp [hceil]
  refine sparseJLMatrixMeasure_isGeometryPreserving (by norm_num) (by norm_num) (by decide)
    (by decide) ?_ ?_ <;> rw [hq] <;> norm_num

end JLLemmaAndWitnesses

end Papers.arxiv_2402_10232

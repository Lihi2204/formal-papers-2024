module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import Papers.arxiv_2402_10232.BetaSphere
public import Papers.arxiv_2402_10232.TailMoments
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Hermitian

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Counterexamples and Source-Discrepancy Analysis for `arXiv:2402.10232v4`

This module formalizes compiling, genuine-carrier counterexamples under all standing assumptions
for six minor statement and proof discrepancies identified in Yingru Li, *"Simple, unified
analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v4`):

1. **`thm:hdhw-diag` (`appendix/nnd-hdhw.tex:2-10`)**: `thm_hdhw_diag_counterexample` exhibits
   `n = 1`, `m = 1`, `A = 1`, `X₀ = rademacherEuclideanVec (Fin 1)` satisfying independence, mean
   zero, `1`-sub-Gaussianity, and `0 ≤ A 0 0`, yet at `t = 1` the tail probability is `1` while
   the unshifted exponential bound is strictly less than `1` for every `C > 0`.
2. **`lem:mgf-beta` (`sections/jl.tex:244-249, 259-263`)**: `lem_mgf_beta_neg_lam_counterexample`
   refutes the unrestricted `λ ∈ ℝ` MGF bound on `Beta(2, 1)` at `λ = -6`, and
   `lem_mgf_beta_proof_kurtosis_counterexample` refutes the proof's central-moment inequality
   `m_p ≤ Var(X)^{p/2} / p!!` (`jl.tex:261-263`) on `Beta(5, 1)` at `p = 4` using
   `betaMeasure_centralMoment_recurrence`.
3. **`lem:bernoulli-complex-moment` (`sections/jl.tex:144-150`)**:
   `lem_bernoulli_complex_moment_diag_counterexample` (`i = j`) and
   `lem_bernoulli_complex_moment_offdiag_counterexample` (`i ≠ j`, `s = m`) refute the stated
   bound missing `i ≠ j` and the `+ s² / m` mean shift.
4. **`lem:spectral-norm-eps-net` (`sections/cov-factor.tex:22-28`)**:
   `lem_spectral_norm_eps_net_counterexample` gives `d = 1`, `A = 1`, `ε = 3 / 4 ∈ (0, 1)`, and
   `C = {-e₀, e₀}` where `(1 - 2 ε)⁻¹ = -2 < 1 = ‖A‖`.
5. **`def:bernstein` (`sections/jl.tex:223-229`)**: `def_bernstein_degenerate_counterexample`
   shows `m = 1`, `n = 1`, `z ≡ 0` satisfies literal `IsBernsteinJL` while failing geometry
   preservation for all `ε ∈ (0, 1)` and `δ < 1`.
6. **`ex:unifcube` (`sections/jl.tex:283`)**: `ex_unifcube_constant_counterexample` shows that
   `binaryJLVec 2` has MGF `cosh (1 / √2) > exp (1 / 8)` at `v = e₀`, `λ = 1`, disproving the
   claimed `1 / m` sub-Gaussian constant (`1 / √m` is the true constant).

## Axiom verification

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2402_10232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat RealInnerProductSpace InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Unshifted Diagonal HDHW Counterexample (`thm:hdhw-diag`) -/

section HDHWDiagErratum

/-- **Counterexample to unshifted `thm:hdhw-diag` (`appendix/nnd-hdhw.tex:2-10`)**:
with `n = 1`, `m = 1`, `P = rademacherProductMeasure (Fin 1)`,
`X₀ = rademacherEuclideanVec (Fin 1)`, and `A = 1 : Matrix (Fin 1) (Fin 1) ℝ`, all standing
hypotheses hold (independence, mean zero, `1`-sub-Gaussianity, and `0 ≤ A 0 0`), yet at `t = 1`
the quadratic form equals `1` everywhere, giving probability
`1 > exp (-C * min (1 / (1 * 1⁴ * ‖A‖_F²)) (1 / (1² * ‖A‖)))` for every universal constant
`C > 0` (`‖A‖` is the Euclidean operator norm). -/
theorem thm_hdhw_diag_counterexample :
    let P := rademacherProductMeasure (Fin 1)
    let X : Fin 1 → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ rademacherEuclideanVec (Fin 1)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, IsSubgaussianVecK (X i) 1 P) ∧
      (∀ i, 0 ≤ A i i) ∧
      ‖A‖ = 1 ∧
      (∑ i : Fin 1, ∑ j : Fin 1, A i j ^ 2) = 1 ∧
      P.real {ω | (1 : ℝ) ≤ |∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪X i ω, X j ω⟫_ℝ|} = 1 ∧
      ∀ C : ℝ, 0 < C →
        Real.exp (-C * min ((1 : ℝ) ^ 2 / ((1 : ℝ) * (1 : ℝ) ^ 4 *
            ∑ i : Fin 1, ∑ j : Fin 1, A i j ^ 2))
          ((1 : ℝ) / ((1 : ℝ) ^ 2 * ‖A‖))) <
          P.real {ω | (1 : ℝ) ≤ |∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪X i ω, X j ω⟫_ℝ|} := by
  dsimp only
  let P := rademacherProductMeasure (Fin 1)
  let X : Fin 1 → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ rademacherEuclideanVec (Fin 1)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hprob : IsProbabilityMeasure P :=
    instIsProbabilityMeasureRademacherProductMeasure (Fin 1)
  have hindep : iIndepFun X P := ProbabilityTheory.iIndepFun.of_subsingleton
  have hrad_eq : rademacherEuclideanVec (Fin 1) = binaryJLVec 1 := by
    ext ω k
    simp [binaryJLVec_apply, rademacherEuclideanVec_apply]
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun _ ↦ by
    simpa [X, hrad_eq] using integral_binaryJLVec 1
  have hsubg : ∀ i, IsSubgaussianVecK (X i) 1 P := fun _ ↦
    (isSubgaussianVecK_iff_forall_sphere _ 1 P).mpr fun v hv ↦
      (isSubgaussianK_iff _ 1 P).mpr (by
        simpa [X] using
          (isSubgaussianVec_rademacherEuclideanVec (Fin 1)).hasSubgaussianMGF_inner_of_norm_le_one
            hv.le)
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦ by simp [A]
  have hA_op : ‖A‖ = 1 := by
    rw [show A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) from Matrix.diagonal_one.symm,
      Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hA_frob : (∑ i : Fin 1, ∑ j : Fin 1, A i j ^ 2) = 1 := by simp [A]
  have hquad : ∀ ω : Fin 1 → Bool,
      ∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪X i ω, X j ω⟫_ℝ = 1 := fun ω ↦ by
    simp only [A, X, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, one_mul, real_inner_self_eq_norm_sq, norm_rademacherEuclideanVec,
      Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_pow]
  have hset : {ω : Fin 1 → Bool |
      (1 : ℝ) ≤ |∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪X i ω, X j ω⟫_ℝ|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, hquad ω, abs_one, le_refl]
  have hprob1 : P.real {ω |
      (1 : ℝ) ≤ |∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪X i ω, X j ω⟫_ℝ|} = 1 := by
    rw [hset, probReal_univ]
  refine ⟨hprob, hindep, hmean, hsubg, hdiag, hA_op, hA_frob, hprob1, fun C hC ↦ ?_⟩
  rw [hA_op, hA_frob, hprob1]
  norm_num [Real.exp_lt_one_iff, hC]

end HDHWDiagErratum

/-! ### 2. Asymmetric Beta MGF and Kurtosis Counterexamples (`lem:mgf-beta`) -/

section BetaMGFErrata

/-- **Counterexample to unrestricted `λ` in `lem:mgf-beta` (`sections/jl.tex:244-249`)**:
for `α = 2 ≥ β = 1 > 0` and `λ = -6 < 0`, the exact centered MGF of `Beta(2, 1)` is
`(exp 4 - 7 * exp (-2)) / 18 > exp 1 = exp ((-6)² * Var(Beta(2, 1)) / 2)`. -/
theorem lem_mgf_beta_neg_lam_counterexample :
    let α : ℝ := 2
    let β : ℝ := 1
    let lam : ℝ := -6
    (0 < β ∧ β ≤ α) ∧
      ∫ x, x ∂betaMeasure α β = 2 / 3 ∧
      variance id (betaMeasure α β) = 1 / 18 ∧
      ∫ x, Real.exp (lam * (x - ∫ y, y ∂betaMeasure α β)) ∂betaMeasure α β =
        (Real.exp 4 - 7 * Real.exp (-2)) / 18 ∧
      Real.exp (lam ^ 2 * variance id (betaMeasure α β) / 2) <
        ∫ x, Real.exp (lam * (x - ∫ y, y ∂betaMeasure α β)) ∂betaMeasure α β := by
  dsimp only
  have hα : (0 : ℝ) < 2 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hmean : ∫ x, x ∂betaMeasure 2 1 = 2 / 3 := by
    rw [betaMeasure_mean hα hβ]
    norm_num
  have hvar : variance id (betaMeasure 2 1) = 1 / 18 := by
    rw [betaMeasure_variance hα hβ]
    norm_num
  have hint_eq :
      ∫ x, Real.exp (-6 * (x - ∫ y, y ∂betaMeasure 2 1)) ∂betaMeasure 2 1 =
        (Real.exp 4 - 7 * Real.exp (-2)) / 18 := by
    rw [hmean, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ,
      ProbabilityTheory.beta_one_right hα]
    simp_rw [smul_eq_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1,
        (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) * Real.exp (-6 * (x - 2 / 3)) =
        ∫ x in (0 : ℝ)..1, x * Real.exp (-6 * (x - 2 / 3)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      norm_num
    rw [hcongr]
    let F : ℝ → ℝ := fun x ↦ (-x / 6 - 1 / 36) * Real.exp (-6 * (x - 2 / 3))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (x * Real.exp (-6 * (x - 2 / 3))) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -t / 6 - 1 / 36) (-1 / 6) x := by
        simpa using (((hasDerivAt_id x).neg.div_const 6).sub_const (1 / 36))
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-6 * (t - 2 / 3)))
          (Real.exp (-6 * (x - 2 / 3)) * (-6)) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (-6 : ℝ) * (t - 2 / 3)) (-6) x := by
          simpa using ((hasDerivAt_id x).sub_const (2 / 3)).const_mul (-6)
        exact hlin.exp
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-6 * (x - 2 / 3))).intervalIntegrable
        0 1)
    rw [hftc]
    dsimp only [F]
    norm_num [mul_sub]
    ring
  have hgt : Real.exp ((-6 : ℝ) ^ 2 * variance id (betaMeasure 2 1) / 2) <
      (Real.exp 4 - 7 * Real.exp (-2)) / 18 := by
    rw [hvar]
    have hexp_lhs : Real.exp ((-6 : ℝ) ^ 2 * (1 / 18) / 2) = Real.exp 1 := by norm_num
    rw [hexp_lhs]
    have he_lo : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h729 : (7.29 : ℝ) < Real.exp 2 := by rw [he2]; nlinarith
    have hneg2 : Real.exp (-2) < 1 / 7.29 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    have h53 : (53.1441 : ℝ) < Real.exp 4 := by
      rw [he4]
      have : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨⟨by norm_num, by norm_num⟩, hmean, hvar, hint_eq, ?_⟩
  rwa [hint_eq]

/-- **Counterexample to the proof step in `lem:mgf-beta` (`sections/jl.tex:259-263`)**:
at `α = 5 ≥ β = 1 > 0` and `p = 4`, the normalized central moment `m_4 = E[(X - μ)⁴] / 4!`
computed via `betaMeasure_centralMoment_recurrence` equals `5 / 72576 = 35 / 508032`, strictly
exceeding the proof's claimed upper bound `Var(X)² / 4!! = (5 / 252)² / 8 = 25 / 508032`
because `(β - α) * E[(X - μ)³] > 0` when `α > β` and `m_3 = -5 / 9072 < 0`. -/
theorem lem_mgf_beta_proof_kurtosis_counterexample :
    let α : ℝ := 5
    let β : ℝ := 1
    let μ := ∫ y, y ∂betaMeasure α β
    let m3 := (∫ x, (x - μ) ^ 3 ∂betaMeasure α β) / (3 ! : ℝ)
    let m4 := (∫ x, (x - μ) ^ 4 ∂betaMeasure α β) / (4 ! : ℝ)
    (0 < β ∧ β ≤ α) ∧
      μ = 5 / 6 ∧
      variance id (betaMeasure α β) = 5 / 252 ∧
      m3 = -5 / 9072 ∧
      m4 = 5 / 72576 ∧
      variance id (betaMeasure α β) ^ 2 / 8 < m4 := by
  dsimp only
  have hα : (0 : ℝ) < 5 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hprob : IsProbabilityMeasure (betaMeasure 5 1) := isProbabilityMeasureBeta hα hβ
  have hmean : ∫ y, y ∂betaMeasure 5 1 = 5 / 6 := by
    rw [betaMeasure_mean hα hβ]
    norm_num
  have hvar : variance id (betaMeasure 5 1) = 5 / 252 := by
    rw [betaMeasure_variance hα hβ]
    norm_num
  have hμ_eq : (5 : ℝ) / (5 + 1) = 5 / 6 := by norm_num
  have hm0 : ∫ x, (x - 5 / (5 + 1 : ℝ)) ^ 0 ∂betaMeasure 5 1 = 1 := by
    simp [probReal_univ]
  have hm1 : ∫ x, (x - 5 / (5 + 1 : ℝ)) ^ 1 ∂betaMeasure 5 1 = 0 := by
    have hid : Integrable (fun x : ℝ ↦ x) (betaMeasure 5 1) := by
      simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
    simp_rw [pow_one]
    rw [integral_sub hid (integrable_const _), hmean, integral_const, probReal_univ, one_smul]
    norm_num
  have hm2 : ∫ x, (x - 5 / (5 + 1 : ℝ)) ^ 2 ∂betaMeasure 5 1 = 5 / 252 := by
    rw [betaMeasure_centralMoment_recurrence hα hβ (p := 2) (by omega), hm1, hm0]
    norm_num
  have hm3 : ∫ x, (x - 5 / (5 + 1 : ℝ)) ^ 3 ∂betaMeasure 5 1 = -5 / 1512 := by
    rw [betaMeasure_centralMoment_recurrence hα hβ (p := 3) (by omega),
      show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, hm2, hm1]
    norm_num
  have hm4 : ∫ x, (x - 5 / (5 + 1 : ℝ)) ^ 4 ∂betaMeasure 5 1 = 5 / 3024 := by
    rw [betaMeasure_centralMoment_recurrence hα hβ (p := 4) (by omega),
      show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl, hm3, hm2]
    norm_num
  have hm3_div : (∫ x, (x - ∫ y, y ∂betaMeasure 5 1) ^ 3 ∂betaMeasure 5 1) / (3 ! : ℝ) =
      -5 / 9072 := by
    rw [hmean, ← hμ_eq, hm3]
    norm_num [Nat.factorial]
  have hm4_div : (∫ x, (x - ∫ y, y ∂betaMeasure 5 1) ^ 4 ∂betaMeasure 5 1) / (4 ! : ℝ) =
      5 / 72576 := by
    rw [hmean, ← hμ_eq, hm4]
    norm_num [Nat.factorial]
  refine ⟨⟨by norm_num, by norm_num⟩, hmean, hvar, hm3_div, hm4_div, ?_⟩
  rw [hvar, hm4_div]
  norm_num

end BetaMGFErrata

/-! ### 3. Sparse Mask Intersection Moment Counterexamples (`lem:bernoulli-complex-moment`) -/

section SparseMaskErrata

private lemma sparse_moment_threshold {C : ℝ} (hC : 0 < C) :
    let m : ℕ := (Nat.ceil (2 * C) + 2) ^ 2
    1 ≤ m ∧ C * (Real.sqrt ((m : ℝ) ^ 2 / (m : ℝ) * (1 : ℝ)) + (1 : ℝ)) < (m : ℝ) := by
  intro m
  set k : ℕ := Nat.ceil (2 * C) + 2
  have hk2 : 2 ≤ k := by omega
  have hm_ge : 1 ≤ m := Nat.one_le_pow 2 _ (by omega)
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hC_lt : 2 * C < (k : ℝ) := by
    have hceil : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have hcast : (k : ℝ) = (Nat.ceil (2 * C) : ℝ) + 2 := by
      dsimp [k]; push_cast; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge
  have hm_cast : (m : ℝ) = (k : ℝ) ^ 2 := by
    dsimp [m, k]; push_cast; ring
  have hsqrt : Real.sqrt ((m : ℝ) ^ 2 / (m : ℝ) * (1 : ℝ)) = (k : ℝ) := by
    rw [mul_one, pow_two, mul_div_cancel_right₀ _ hm_pos.ne', hm_cast,
      Real.sqrt_sq (by positivity)]
  refine ⟨hm_ge, ?_⟩
  rw [hsqrt, hm_cast]
  nlinarith

/-- **Diagonal counterexample to `lem:bernoulli-complex-moment` (`sections/jl.tex:144-150`)**:
because `i ≠ j` is omitted, for any `C > 0` taking `i = j = 0`, `s = m` large, and `p = 1`
gives `(E[(∑ k, η_{0k}²)¹])^(1/1) = m > C * (√(m² / m · 1) + 1)`. -/
theorem lem_bernoulli_complex_moment_diag_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧
      let s := m
      let μ : Measure (Fin 1 → Finset (Fin m)) := Measure.pi fun _ ↦ sparseSubsetLaw m s
      (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω 0) k * sparseMaskVec m (ω 0) k) ^ 1 ∂μ) ^
          (1 / (1 : ℝ)) = (m : ℝ) ∧
        C * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (1 : ℝ)) + (1 : ℝ)) <
          (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω 0) k * sparseMaskVec m (ω 0) k) ^ 1 ∂μ) ^
            (1 / (1 : ℝ)) := by
  obtain ⟨hm_ge, hlt⟩ := sparse_moment_threshold hC
  refine ⟨(Nat.ceil (2 * C) + 2) ^ 2, hm_ge, ?_⟩
  have hmom : (∫ ω, (∑ k : Fin ((Nat.ceil (2 * C) + 2) ^ 2),
      sparseMaskVec ((Nat.ceil (2 * C) + 2) ^ 2) (ω 0) k *
        sparseMaskVec ((Nat.ceil (2 * C) + 2) ^ 2) (ω 0) k) ^ 1
      ∂(Measure.pi fun _ : Fin 1 ↦
        sparseSubsetLaw ((Nat.ceil (2 * C) + 2) ^ 2) ((Nat.ceil (2 * C) + 2) ^ 2))) ^
      (1 / (1 : ℝ)) = ((Nat.ceil (2 * C) + 2) ^ 2 : ℕ) := by
    simpa only [Nat.cast_one] using
      sparseMaskVec_diag_moment_eq (m := (Nat.ceil (2 * C) + 2) ^ 2)
        (s := (Nat.ceil (2 * C) + 2) ^ 2) (n := 1) (p := 1) le_rfl 0 le_rfl
  refine ⟨hmom, ?_⟩
  rw [hmom]
  exact hlt

/-- **Off-diagonal counterexample to `lem:bernoulli-complex-moment` (`sections/jl.tex:144-150`)**:
even when `i ≠ j`, omitting the `+ s² / m` mean shift fails at `s = m`, `p = 1`:
`(E[(∑ k, η_{0k} η_{1k})¹])^(1/1) = m > C * (√(m² / m · 1) + 1)` for all `C > 0` once `m` is
sufficiently large. -/
theorem lem_bernoulli_complex_moment_offdiag_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, 1 ≤ m ∧
      let s := m
      let i : Fin 2 := 0
      let j : Fin 2 := 1
      let μ : Measure (Fin 2 → Finset (Fin m)) := Measure.pi fun _ ↦ sparseSubsetLaw m s
      i ≠ j ∧
        (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω j) k) ^ 1 ∂μ) ^
            (1 / (1 : ℝ)) = (m : ℝ) ∧
          C * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (1 : ℝ)) + (1 : ℝ)) <
            (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω j) k) ^ 1 ∂μ) ^
              (1 / (1 : ℝ)) := by
  obtain ⟨hm_ge, hlt⟩ := sparse_moment_threshold hC
  set m : ℕ := (Nat.ceil (2 * C) + 2) ^ 2
  have hpow_eq : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  have hae_single : ∀ᵐ S ∂sparseSubsetLaw m m, S = Finset.univ := by
    rw [ae_iff, sparseSubsetLaw_def, hpow_eq, Finset.coe_singleton]
    have hU1 : uniformOn ({Finset.univ} : Set (Finset (Fin m))) {Finset.univ} = 1 :=
      ProbabilityTheory.uniformOn_self (Set.finite_singleton _) (Set.singleton_nonempty _)
    have : IsProbabilityMeasure (uniformOn ({Finset.univ} : Set (Finset (Fin m)))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.finite_singleton _)
        (Set.singleton_nonempty _)
    rw [show {a : Finset (Fin m) | ¬ a = Finset.univ} =
        ({Finset.univ} : Set (Finset (Fin m)))ᶜ from rfl,
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, hU1,
      tsub_self]
  let μ : Measure (Fin 2 → Finset (Fin m)) := Measure.pi fun _ ↦ sparseSubsetLaw m m
  have : IsProbabilityMeasure (sparseSubsetLaw m m) := isProbabilityMeasure_sparseSubsetLaw le_rfl
  have : IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hae_coord (a : Fin 2) : ∀ᵐ ω ∂μ, ω a = Finset.univ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ sparseSubsetLaw m m) a).quasiMeasurePreserving.ae
      hae_single
  have hae_sum : ∀ᵐ ω ∂μ,
      (∑ k : Fin m, sparseMaskVec m (ω 0) k * sparseMaskVec m (ω 1) k) ^ 1 = (m : ℝ) := by
    filter_upwards [hae_coord 0, hae_coord 1] with ω h0 h1
    simp [h0, h1, sparseMaskVec_apply]
  have hmom : (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω 0) k * sparseMaskVec m (ω 1) k) ^ 1 ∂μ) ^
      (1 / (1 : ℝ)) = (m : ℝ) := by
    rw [integral_congr_ae hae_sum, integral_const, probReal_univ, one_smul, div_one,
      Real.rpow_one]
  refine ⟨m, hm_ge, by decide, hmom, ?_⟩
  rw [hmom]
  exact hlt

end SparseMaskErrata

/-! ### 4. Spectral-Norm $\varepsilon$-Net Counterexample (`lem:spectral-norm-eps-net`) -/

section SpectralNetErratum

/-- **Counterexample to `lem:spectral-norm-eps-net` (`sections/cov-factor.tex:22-28`)**:
for `d = 1`, `A = 1` (Hermitian), `ε = 3 / 4 ∈ (0, 1)`, and `C = {-e₀, e₀}`, the set `C` is a
`(3 / 4)`-cover of the unit sphere `S⁰ ⊆ EuclideanSpace ℝ (Fin 1)`, yet
`(1 - 2 * ε)⁻¹ * sup_{x ∈ C} |⟪x, A x⟫| = -2 < 1 = ‖A‖ = sup_{x ∈ S⁰} |⟪x, A x⟫|` (because the
claimed range `ε ∈ (0, 1)` fails to enforce `ε < 1 / 2`). -/
theorem lem_spectral_norm_eps_net_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ε : ℝ := 3 / 4
    let C : Finset (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
    A.IsHermitian ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (C : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (⟨ε, by norm_num⟩ : ℝ≥0)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (C : Set _) ∧
      ‖A‖ = 1 ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
        Metric.sphere 0 1) = 1 ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) '' (C : Set _)) = 1 ∧
      (1 - 2 * ε)⁻¹ * sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
        (C : Set _)) < ‖A‖ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let C : Finset (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hC_sub : (C : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.sphere 0 1 := by
    intro x hx
    simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [he₀_norm]
  have h_sphere_sub : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      x ∈ (C : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hsq : x 0 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hx
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs] using h
    rcases sq_eq_one_iff.mp hsq with hx1 | hx1
    · have : x = e₀ := by
        ext i; fin_cases i; simp [e₀, hx1]
      simp [C, this]
    · have : x = -e₀ := by
        ext i; fin_cases i; simp [e₀, hx1]
      simp [C, this]
  have hcover : Metric.IsCover (⟨3 / 4, by norm_num⟩ : ℝ≥0)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (C : Set _) :=
    fun x hx ↦ ⟨x, h_sphere_sub x hx, by simp⟩
  have hA_op : ‖A‖ = 1 := by
    rw [show A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) from Matrix.diagonal_one.symm,
      Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hC_img : (fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
      (C : Set _) = {1} := by
    ext y
    simp only [C, A, Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · simp [he₀_norm]
      · simp [he₀_norm]
    · rintro rfl
      exact ⟨e₀, Or.inr rfl, by simp [he₀_norm]⟩
  have hS_img : (fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
      Metric.sphere 0 1 = {1} := by
    have hset : (C : Set (EuclideanSpace ℝ (Fin 1))) = Metric.sphere 0 1 :=
      Set.Subset.antisymm hC_sub h_sphere_sub
    rw [← hset, hC_img]
  have hsup_S : sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
      Metric.sphere 0 1) = 1 := by
    rw [hS_img, csSup_singleton]
  have hsup_C : sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪x, A.toEuclideanLin x⟫_ℝ|) ''
      (C : Set _)) = 1 := by
    rw [hC_img, csSup_singleton]
  refine ⟨Matrix.isHermitian_one, by norm_num, hC_sub, hcover, hA_op, hsup_S, hsup_C, ?_⟩
  rw [hsup_C, hA_op]
  norm_num

end SpectralNetErratum

/-! ### 5. Literal Bernstein JL Degeneracy Counterexample (`def:bernstein`) -/

section BernsteinDegeneracyErratum

/-- **Counterexample to literal `def:bernstein` (`sections/jl.tex:223-229`)**:
taking `m = 1`, `n = 1`, `P = Measure.dirac ()`, and `z ≡ 0`, all conditions of literal
`IsBernsteinJL` hold, yet for every `ε ∈ (0, 1)` and `δ < 1`, at `x = e₀` the failure event has
probability `1 > δ`, so geometry preservation fails (`IsGeometryPreserving`). -/
theorem def_bernstein_degenerate_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let z : Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let D : Measure (Matrix (Fin 1) (Fin 1) ℝ) :=
      P.map fun ω ↦ matrixOfColumns (fun i ↦ z i ω)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsBernsteinJL z P ∧
      ‖e₀‖ = 1 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ : ℝ, δ < 1 →
        P.real {ω | ε * ‖e₀‖ ^ 2 ≤
            |‖jlProjApply (matrixOfColumns (fun i ↦ z i ω)) e₀‖ ^ 2 - ‖e₀‖ ^ 2|} = 1 ∧
          ¬ IsGeometryPreserving D ε δ := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  let z : Fin 1 → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let D : Measure (Matrix (Fin 1) (Fin 1) ℝ) :=
    P.map fun ω ↦ matrixOfColumns (fun i ↦ z i ω)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hbern : IsBernsteinJL z P := by
    rw [isBernsteinJL_iff]
    refine ⟨inferInstance, ProbabilityTheory.iIndepFun.of_subsingleton, fun _ ↦ ?_,
      fun _ ↦ by simp [z], ⟨1, zero_lt_one, fun _ k hk ↦ ?_⟩⟩
    · exact (isSubgaussianVecK_iff_forall_sphere _ _ P).mpr fun v _ ↦
        (isSubgaussianK_iff _ _ P).mpr (by
          simpa [z] using
            (ProbabilityTheory.HasSubgaussianMGF.fun_zero (Ω := Unit) (μ := P)).mono
              (by positivity : (0 : ℝ≥0) ≤ ⟨1 / Real.sqrt (1 : ℕ), by positivity⟩ ^ 2))
    · simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, sub_self, abs_zero, zero_pow (by omega : k ≠ 0), Nat.cast_one, div_one,
        Real.one_rpow, mul_one, one_mul]
      positivity
  have hproj0 : ∀ ω : Unit, jlProjApply (matrixOfColumns (fun i ↦ z i ω)) e₀ = 0 := fun ω ↦ by
    ext k
    simp [z]
  have hD_dirac : D = Measure.dirac 0 := by
    have hconst : (fun ω : Unit ↦ matrixOfColumns (fun i ↦ z i ω)) = fun _ ↦ 0 := by
      funext ω; ext k i; simp [z]
    rw [show D = P.map (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) from by rw [← hconst],
      Measure.map_const, measure_univ, one_smul]
  refine ⟨hbern, he₀_norm, fun ε hε δ hδ ↦ ⟨?_, ?_⟩⟩
  · have hset : {ω : Unit | ε * ‖e₀‖ ^ 2 ≤
        |‖jlProjApply (matrixOfColumns (fun i ↦ z i ω)) e₀‖ ^ 2 - ‖e₀‖ ^ 2|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hproj0 ω, norm_zero, he₀_norm]
      norm_num
      exact hε.2.le
    rw [hset, probReal_univ]
  · intro hgp
    have hbound := (isGeometryPreserving_def D ε δ).mp hgp |>.2 e₀
    have h0_not_mem : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∉
        {M : Matrix (Fin 1) (Fin 1) ℝ |
          (1 - ε) * ‖e₀‖ ^ 2 ≤ ‖jlProjApply M e₀‖ ^ 2 ∧
            ‖jlProjApply M e₀‖ ^ 2 ≤ (1 + ε) * ‖e₀‖ ^ 2} := by
      simp only [Set.mem_ofPred_eq, not_and, he₀_norm, one_pow, mul_one]
      have h0 : jlProjApply (0 : Matrix (Fin 1) (Fin 1) ℝ) e₀ = 0 := by ext k; simp
      rw [h0, norm_zero]
      intro hle
      linarith [hε.2]
    rw [hD_dirac, measureReal_def, Measure.dirac_apply,
      Set.indicator_of_notMem h0_not_mem, ENNReal.toReal_zero] at hbound
    linarith

end BernsteinDegeneracyErratum

/-! ### 6. Binary-Cube Sub-Gaussian Constant Counterexample (`ex:unifcube`) -/

section UnifCubeErratum

/-- **Counterexample to the `1 / m` constant in `ex:unifcube` (`sections/jl.tex:283`)**:
at `m = 2`, `v = e₀ ∈ S¹`, and `λ = 1`, the MGF of `⟪v, binaryJLVec 2⟫` under
`rademacherProductMeasure (Fin 2)` equals `cosh (1 / √2) > exp (1² / (2 * 2²)) = exp (1 / 8)`,
so `binaryJLVec 2` is not `(1 / 2)`-sub-Gaussian (`1 / √m` is the true sub-Gaussian constant). -/
theorem ex_unifcube_constant_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lam : ℝ := 1
    let P := rademacherProductMeasure (Fin 2)
    ‖v‖ = 1 ∧
      ∫ ω, Real.exp (lam * ⟪v, binaryJLVec 2 ω⟫_ℝ) ∂P = Real.cosh (1 / Real.sqrt 2) ∧
      Real.exp (lam ^ 2 / (2 * (2 : ℝ) ^ 2)) < ∫ ω, Real.exp (lam * ⟪v, binaryJLVec 2 ω⟫_ℝ) ∂P ∧
      ¬ IsSubgaussianVecK (binaryJLVec 2) (1 / 2 : ℝ≥0) P := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let P := rademacherProductMeasure (Fin 2)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let g : Bool → ℝ := fun b ↦ Real.exp ((1 / Real.sqrt 2) * (if b then 1 else -1))
  have hmgf_eq :
      ∫ ω, Real.exp ((1 : ℝ) * ⟪v, binaryJLVec 2 ω⟫_ℝ) ∂P = Real.cosh (1 / Real.sqrt 2) := by
    have hinner : ∀ ω : Fin 2 → Bool,
        Real.exp ((1 : ℝ) * ⟪v, binaryJLVec 2 ω⟫_ℝ) = g (ω 0) := fun ω ↦ by
      simp [v, g, EuclideanSpace.inner_single_left, binaryJLVec_apply]
    simp_rw [hinner]
    have hmap : ∫ ω : Fin 2 → Bool, g (ω 0) ∂P = ∫ b, g b ∂μ₀ := by
      change ∫ ω : Fin 2 → Bool, g (ω 0) ∂rademacherProductMeasure (Fin 2) = ∫ b, g b ∂μ₀
      rw [rademacherProductMeasure_def]
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).map_eq]
      exact (integral_map (measurable_pi_apply 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    rw [hmap]
    dsimp only [μ₀, g]
    rw [integral_bernoulliMeasure]
    norm_num
    rw [Real.cosh_eq]
    ring
  have hgt : Real.exp ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) < Real.cosh (1 / Real.sqrt 2) := by
    set x : ℝ := 1 / Real.sqrt 2
    have hx_pos : 0 < x := by positivity
    have hx_sq : x ^ 2 = 1 / 2 := by
      dsimp [x]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hx_gt : (7 : ℝ) / 10 < x := by
      have hsq2 : Real.sqrt 2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp [x]
      rw [one_div, lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)]
      linarith
    have hsum4 := Real.sum_le_exp_of_nonneg hx_pos.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum4
    have hfac3 : ((3 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hsum4
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hcosh_ge : (277 : ℝ) / 240 < Real.cosh x := by
      have hcosh : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
      have hx3 : (7 : ℝ) / 20 < x ^ 3 := by
        rw [show x ^ 3 = x ^ 2 * x by ring, hx_sq]
        linarith
      linarith
    have h15 : (1.15 : ℝ) < Real.cosh x := by linarith
    have hpow8 : (1.15 : ℝ) ^ 8 < (Real.cosh x) ^ 8 :=
      pow_lt_pow_left₀ h15 (by positivity) (by norm_num)
    have hexp_pow8 : Real.exp ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ^ 8 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp_lt : Real.exp ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ^ 8 < (Real.cosh x) ^ 8 := by
      rw [hexp_pow8]
      linarith [Real.exp_one_lt_three, hpow8]
    exact lt_of_pow_lt_pow_left₀ 8 (Real.cosh_pos x).le hexp_lt
  have hnot : ¬ IsSubgaussianVecK (binaryJLVec 2) (1 / 2 : ℝ≥0) P := by
    intro hsub
    have hmgf := ((isSubgaussianK_iff _ (1 / 2 : ℝ≥0) P).mp
      ((isSubgaussianVecK_iff_forall_sphere _ (1 / 2 : ℝ≥0) P).mp hsub v hv_norm)).mgf_le 1
    rw [mgf, hmgf_eq] at hmgf
    have hc : (((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      push_cast; norm_num
    rw [hc] at hmgf
    have hexp : Real.exp ((1 / 4 : ℝ) * 1 ^ 2 / 2) =
        Real.exp ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) := by norm_num
    linarith [hgt, hmgf, hexp]
  exact ⟨hv_norm, hmgf_eq, hmgf_eq ▸ hgt, hnot⟩

end UnifCubeErratum

end Papers.arxiv_2402_10232

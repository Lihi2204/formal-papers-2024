module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10032.OracleInequality
public import Papers.arxiv_2402_10032.OperatorNormBound
public import Papers.arxiv_2402_10032.MatrixModelOrlicz

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Permuted Nuclear-Norm Least Squares and Dimension-Free Frobenius Bounds

Formalizes the main estimator, main theorems, tuning remark, motivating rank-one example, and
counterexamples to typographical slips in Nikita Puchkin and Maxim Rakhuba,
*Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`):

- **Permuted nuclear-norm penalized least-squares estimator** (`permutedNuclearLS`,
  `permutedNuclearLS_def`, `rearrangement_permutedNuclearLS`,
  `isMin_nuclearPenalizedLSObj_rearrangement_iff_eq_permutedNuclearLS`):
  `\widetilde{Σ} = \mathcal{R}^{-1}(\mathrm{SVT}_{\lambda/2}(\mathcal{R}(\widehat{Σ})))`
  (`\eqref{eq:estimate}`).
- **Main Frobenius error bound (Theorem 2.5)**
  (`measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le`,
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_lt`,
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_standardized`,
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_matrixModel`,
  `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_rankOne`):
  dimension-free high-probability Frobenius bound `‖\widetilde{Σ} - Σ‖_F^2 ≤ 3 λ^2 K / 2` (and
  strict inequality for `K > 0`, `λ > 0`) under `HasQuadFormExpMoment` (`Assumption 2.3`) and for
  structured matrix models (`Proposition 2.4`), together with the `K = 1` specialization.
- **Parameter tuning bound (Remark, Section 2)** (`permutedNuclearLS_tuned_bound`): upper bound
  when `λ` also satisfies `λ ≤ C ω (∑_j ‖Φ_j‖ ‖Ψ_j‖) √(13/(2n)(α + β) + 13 log(4/δ)/n)`.
- **Motivating Kronecker rank-one example (Example 1.1)**
  (`sampleLeftCov`, `sampleRightCov`, `integral_sampleLeftCov_eq_trace_mul`,
  `integral_sampleRightCov_eq_trace_mul`, `norm_mul_opEffectiveRank_add_eq`,
  `norm_mul_opEffectiveRank_mul_eq`): unbiasedness of Leng–Pan marginal estimators and replacement
  of `r(Φ) r(Ψ)` by `r(Φ) + r(Ψ)`.
- **Counterexamples to typographical slips** (`exists_counterexample_ro_sigma_rank_eq`,
  `exists_counterexample_step4_factor_two`, `exists_counterexample_appendix_f_ineq_direction`):
  verified counterexamples to `\eqref{eq:ro_sigma_rank}`, Step 4 (line 642), and Appendix F
  (`\eqref{eq:fr_norm_3_bound}`, line 1069).

## Source correspondence & errata

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`):
- Example 1.1 (`\label{ex:kronecker_rank_one}`, lines 119–164).
- Estimator `\eqref{eq:estimate}` (lines 259–268).
- Theorem 2.5 (`\label{th:fr_norm_bound}`, lines 314–334) and proof (Section 3, lines 369–430).
- Remark (lines 336–350) and `K = 1` discussion (lines 360–366).
- Errata documented in `README.md#formalization-notes`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2402_10032

/-! ### 1. Permuted Nuclear-Norm Penalized Least-Squares Estimator (`\eqref{eq:estimate}`) -/

section PermutedEstimator

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

/-- The permuted nuclear-norm penalized least-squares covariance estimator (`\eqref{eq:estimate}`):
`permutedNuclearLS lam SigmaHat = rearrangementInv (singularValueThreshold (lam / 2)
(rearrangement SigmaHat))`. -/
@[expose] noncomputable def permutedNuclearLS (lam : ℝ) (SigmaHat : Matrix (p × q) (p × q) ℝ) :
    Matrix (p × q) (p × q) ℝ :=
  rearrangementInv (Matrix.singularValueThreshold (lam / 2) (rearrangement SigmaHat))

/-- Definitional formula for `permutedNuclearLS`. -/
theorem permutedNuclearLS_def (lam : ℝ) (SigmaHat : Matrix (p × q) (p × q) ℝ) :
    permutedNuclearLS lam SigmaHat =
      rearrangementInv (Matrix.singularValueThreshold (lam / 2) (rearrangement SigmaHat)) :=
  rfl

/-- Applying `rearrangement` to `permutedNuclearLS lam SigmaHat` recovers the soft-thresholded
rearranged matrix `singularValueThreshold (lam / 2) (rearrangement SigmaHat)`. -/
@[simp]
theorem rearrangement_permutedNuclearLS (lam : ℝ) (SigmaHat : Matrix (p × q) (p × q) ℝ) :
    rearrangement (permutedNuclearLS lam SigmaHat) =
      Matrix.singularValueThreshold (lam / 2) (rearrangement SigmaHat) :=
  rearrangement_rearrangementInv _

/-- Variational optimality (`\eqref{eq:estimate}`): for `0 ≤ lam`, `Rtilde` globally minimizes the
nuclear-norm penalized least-squares objective `nuclearPenalizedLSObj lam (rearrangement SigmaHat)`
if and only if `rearrangementInv Rtilde = permutedNuclearLS lam SigmaHat`. -/
theorem isMin_nuclearPenalizedLSObj_rearrangement_iff_eq_permutedNuclearLS
    {lam : ℝ} (hlam : 0 ≤ lam) (SigmaHat : Matrix (p × q) (p × q) ℝ)
    (Rtilde : Matrix (p × p) (q × q) ℝ) :
    (∀ R : Matrix (p × p) (q × q) ℝ,
      nuclearPenalizedLSObj lam (rearrangement SigmaHat) Rtilde ≤
        nuclearPenalizedLSObj lam (rearrangement SigmaHat) R) ↔
      rearrangementInv Rtilde = permutedNuclearLS lam SigmaHat := by
  rw [isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold hlam, permutedNuclearLS_def]
  exact ⟨fun h ↦ congrArg rearrangementInv h, fun h ↦ by
    simpa only [rearrangement_rearrangementInv] using congrArg rearrangement h⟩

/-- Global optimality of `rearrangement (permutedNuclearLS lam SigmaHat)` for `0 ≤ lam`. -/
theorem isMin_nuclearPenalizedLSObj_rearrangement_permutedNuclearLS
    {lam : ℝ} (hlam : 0 ≤ lam) (SigmaHat : Matrix (p × q) (p × q) ℝ)
    (R : Matrix (p × p) (q × q) ℝ) :
    nuclearPenalizedLSObj lam (rearrangement SigmaHat)
        (rearrangement (permutedNuclearLS lam SigmaHat)) ≤
      nuclearPenalizedLSObj lam (rearrangement SigmaHat) R := by
  have h := (isMin_nuclearPenalizedLSObj_rearrangement_iff_eq_permutedNuclearLS hlam SigmaHat
    (rearrangement (permutedNuclearLS lam SigmaHat))).mpr (rearrangementInv_rearrangement _)
  exact h R

end PermutedEstimator

/-! ### 2. Main Dimension-Free Frobenius Bounds (Theorem 2.5 & Corollaries) -/

section MainTheorem

open scoped Matrix.Norms.L2Operator

private lemma measurable_matrix {α m n : Type*} [MeasurableSpace α] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, Measurable (fun a ↦ f a i j)) : Measurable f := by
  change Measurable (fun a (i : m) (j : n) ↦ f a i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hf i j

private lemma posSemidef_mul_self_transpose {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) : (A * Aᵀ).PosSemidef := by
  let _ := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun x ↦ ?_⟩
  have heq : star x ⬝ᵥ (A * Aᵀ) *ᵥ x = ∑ k : n, (∑ i : m, A i k * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, sq]
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Theorem 2.5**: dimension-free high-probability Frobenius error
bound for the permuted nuclear-norm penalized least-squares estimator `permutedNuclearLS`.
Under `Assumption 2.3` (`HasQuadFormExpMoment`) and the sample-size condition
`(1/(2n))(max r(Φ_j)² + max r(Ψ_j)²) + log(4/δ)/n ≤ 1`, for any `lam` at least
`5 * ω * (∑ j, ‖Φ j‖ * ‖Ψ j‖) * √(13/(2n)(α + β) + 13 log(4/δ)/n)`, we have
`‖permutedNuclearLS lam SigmaHat - Sigma‖_F ^ 2 ≤ 3 * lam ^ 2 * K / 2` with probability at least
`1 - δ`. -/
theorem measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ} (hX₀_orlicz : HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (∑ j : K, Φ j ⊗ₖ Ψ j) ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1)
    {lam : ℝ}
    (hlam : 5 * ω * (∑ j : K, ‖Φ j‖ * ‖Ψ j‖) *
      Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)) ≤ lam) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam (sampleCov (fun i ↦ (X i ω').vec)) -
          ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2) ≤
      3 * lam ^ 2 * (Fintype.card K : ℝ) / 2} := by
  have hω_pos : 0 < ω := hX₀_orlicz.pos
  have hS_nn : 0 ≤ ∑ j : K, ‖Φ j‖ * ‖Ψ j‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hlam_nn : 0 ≤ lam := (by positivity : 0 ≤ 5 * ω *
    (∑ j : K, ‖Φ j‖ * ‖Ψ j‖) *
    Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      13 * Real.log (4 / δ) / (n : ℝ))).trans hlam
  have hop := measureReal_l2_opNorm_rearrangement_sampleCov_sub_le hn hX₀_meas hX₀_int hX_meas
    hX_indep hX_ident hΦ hΨ hSigma hX₀_orlicz hδ_pos hδ_lt hdelta_cond
  refine hop.trans (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top P _))
  rw [Set.mem_ofPred_eq] at hω' ⊢
  let Sigma : Matrix (p × q) (p × q) ℝ := ∑ j : K, Φ j ⊗ₖ Ψ j
  let SigmaHat : Matrix (p × q) (p × q) ℝ := sampleCov (fun i ↦ (X i ω').vec)
  have hnoise : 2 * ‖rearrangement SigmaHat - rearrangement Sigma‖ ≤ lam := by
    rw [← rearrangement_sub]
    have hmul2 : 2 * ‖rearrangement (SigmaHat - Sigma)‖ ≤
        5 * ω * (∑ j : K, ‖Φ j‖ * ‖Ψ j‖) *
          Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
            13 * Real.log (4 / δ) / (n : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hω' zero_le_two
      exact h2.trans_eq (by ring)
    exact hmul2.trans hlam
  have hrank : (rearrangement Sigma).rank ≤ Fintype.card K := by
    simpa [Sigma] using rank_rearrangement_sum_kronecker_le (Finset.univ : Finset K) Φ Ψ
  have hor := nuclearPenalizedLS_rank_bound_le
    (isMin_nuclearPenalizedLSObj_rearrangement_permutedNuclearLS hlam_nn SigmaHat) hnoise hrank
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_rearrangement (permutedNuclearLS lam SigmaHat - Sigma), rearrangement_sub]
  exact hor

/-- Strict-inequality version of **Theorem 2.5 (`\label{th:fr_norm_bound}`, line 332)**: when
`0 < Fintype.card K` and `0 < lam`,
`‖permutedNuclearLS lam SigmaHat - Sigma‖_F ^ 2 < 3 * lam ^ 2 * K / 2` holds with probability at
least `1 - δ`. -/
theorem measureReal_frobenius_norm_sq_permutedNuclearLS_sub_lt
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (hK : 0 < Fintype.card K)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ} (hX₀_orlicz : HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (∑ j : K, Φ j ⊗ₖ Ψ j) ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : 5 * ω * (∑ j : K, ‖Φ j‖ * ‖Ψ j‖) *
      Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)) ≤ lam) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam (sampleCov (fun i ↦ (X i ω').vec)) -
          ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2) <
      3 * lam ^ 2 * (Fintype.card K : ℝ) / 2} := by
  have hop := measureReal_l2_opNorm_rearrangement_sampleCov_sub_le hn hX₀_meas hX₀_int hX_meas
    hX_indep hX_ident hΦ hΨ hSigma hX₀_orlicz hδ_pos hδ_lt hdelta_cond
  refine hop.trans (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top P _))
  rw [Set.mem_ofPred_eq] at hω' ⊢
  let Sigma : Matrix (p × q) (p × q) ℝ := ∑ j : K, Φ j ⊗ₖ Ψ j
  let SigmaHat : Matrix (p × q) (p × q) ℝ := sampleCov (fun i ↦ (X i ω').vec)
  have hnoise : 2 * ‖rearrangement SigmaHat - rearrangement Sigma‖ ≤ lam := by
    rw [← rearrangement_sub]
    exact ((mul_le_mul_of_nonneg_left hω' zero_le_two).trans_eq (by ring)).trans hlam
  have hrank : (rearrangement Sigma).rank ≤ Fintype.card K := by
    simpa [Sigma] using rank_rearrangement_sum_kronecker_le (Finset.univ : Finset K) Φ Ψ
  have hor := nuclearPenalizedLS_rank_bound_lt
    (isMin_nuclearPenalizedLSObj_rearrangement_permutedNuclearLS hlam_pos.le SigmaHat)
    hnoise hrank hlam_pos hK
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_rearrangement (permutedNuclearLS lam SigmaHat - Sigma), rearrangement_sub]
  exact hor

/-- Standardized-vector formulation of **Theorem 2.5**: when
`Sigma = ∑ j, Φ j ⊗ₖ Ψ j` is positive definite and `Σ^{-1/2} vec(X₀)` satisfies `Assumption 2.3`. -/
theorem measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_standardized
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma_pd : (∑ j : K, Φ j ⊗ₖ Ψ j).PosDef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ}
    (hZ_orlicz : HasQuadFormExpMoment
      (fun ω' ↦ (CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j))⁻¹ *ᵥ (X₀ ω').vec) 1 ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1)
    {lam : ℝ}
    (hlam : 5 * ω * (∑ j : K, ‖Φ j‖ * ‖Ψ j‖) *
      Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)) ≤ lam) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam (sampleCov (fun i ↦ (X i ω').vec)) -
          ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2) ≤
      3 * lam ^ 2 * (Fintype.card K : ℝ) / 2} :=
  measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le hn hX₀_meas hX₀_int hX_meas hX_indep
    hX_ident hΦ hΨ hSigma ((hasQuadFormExpMoment_iff_standardized hSigma_pd).mpr hZ_orlicz)
    hδ_pos hδ_lt hdelta_cond hlam

/-- End-to-end guarantee for the structured matrix model `X₀ = ∑ j, B_j Y_j A_jᵀ`
(`Proposition 2.4` + `Theorem 2.5`): combining `hasQuadFormExpMoment_sum_mul_transpose_of_le`
with `measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le`. -/
theorem measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_of_matrixModel
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    (Y : K → Ω → Matrix q p ℝ) (ω_j : K → ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ j, (open scoped Matrix.Norms.Frobenius in ∫ ω, Y j ω ∂P) = 0)
    (hY_orlicz : ∀ j, HasQuadFormExpMoment (fun ω ↦ (Y j ω).vec) 1 (ω_j j) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (fun ω ↦ ∑ j : K, B j * Y j ω * (A j)ᵀ) P P)
    (hX₀_int : ∀ a b : p × q,
      Integrable (fun ω ↦ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec a *
        (∑ j : K, B j * Y j ω * (A j)ᵀ).vec b) P)
    (hSigma : ∀ a b : p × q,
      (∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ)) a b =
        ∫ ω, (∑ j : K, B j * Y j ω * (A j)ᵀ).vec a *
          (∑ j : K, B j * Y j ω * (A j)ᵀ).vec b ∂P)
    {ω : ℝ}
    (hω : max (2 * (Finset.univ.image ω_j ∪ {0}).max' (by simp))
      (16 * Real.sqrt 2 * (1 + (Finset.univ.image ω_j ∪ {0}).max' (by simp)) /
        Real.log 2) ≤ ω)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) *
        (priorAlpha (fun j ↦ A j * (A j)ᵀ) + priorBeta (fun j ↦ B j * (B j)ᵀ)) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1)
    {lam : ℝ}
    (hlam : 5 * ω * (∑ j : K, ‖A j * (A j)ᵀ‖ * ‖B j * (B j)ᵀ‖) *
      Real.sqrt ((13 / (2 * (n : ℝ))) *
          (priorAlpha (fun j ↦ A j * (A j)ᵀ) + priorBeta (fun j ↦ B j * (B j)ᵀ)) +
        13 * Real.log (4 / δ) / (n : ℝ)) ≤ lam) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam (sampleCov (fun i ↦ (X i ω').vec)) -
          ∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ)‖ ^ 2) ≤
      3 * lam ^ 2 * (Fintype.card K : ℝ) / 2} := by
  have hX₀_meas : Measurable (fun ω ↦ ∑ j : K, B j * Y j ω * (A j)ᵀ) :=
    measurable_matrix fun r c ↦ by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
      exact (Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul ((Matrix.measurable_apply (i := l) (j := k)).comp
          (hY_meas j))).mul measurable_const
  have hΦ : ∀ j : K, (A j * (A j)ᵀ).PosSemidef := fun j ↦ posSemidef_mul_self_transpose (A j)
  have hΨ : ∀ j : K, (B j * (B j)ᵀ).PosSemidef := fun j ↦ posSemidef_mul_self_transpose (B j)
  have hX₀_orlicz := hasQuadFormExpMoment_sum_mul_transpose_of_le A B Y ω_j hY_meas hY_indep
    hY_mean hY_orlicz hω
  exact measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le hn hX₀_meas hX₀_int hX_meas
    hX_indep hX_ident hΦ hΨ hSigma hX₀_orlicz hδ_pos hδ_lt hdelta_cond hlam

/-- Kronecker rank-one (`K = 1`) specialization of **Theorem 2.5** (Section 2, lines 360–365):
when `Σ = Φ ⊗ₖ Ψ` and `lam` is chosen at the threshold
`5 * ω * ‖Φ ⊗ₖ Ψ‖_op * √(13/(2n) (r(Φ)² + r(Ψ)²) + 13 log(4/δ)/n)`, we have
`‖permutedNuclearLS lam SigmaHat - Φ ⊗ₖ Ψ‖_F ^ 2 ≤ (75 / 2) * ω ^ 2 * ‖Φ ⊗ₖ Ψ‖_op ^ 2 *
(13/(2n) (r(Φ)² + r(Ψ)²) + 13 log(4/δ)/n)` with probability at least `1 - δ`. -/
theorem measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le_rankOne
    {Ω p q : Type*} [MeasurableSpace Ω]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : Matrix p p ℝ} {Ψ : Matrix q q ℝ}
    (hΦ : Φ.PosSemidef) (hΨ : Ψ.PosSemidef)
    (hSigma : ∀ a b : p × q, (Φ ⊗ₖ Ψ) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ} (hX₀_orlicz : HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (Φ ⊗ₖ Ψ) ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (opEffectiveRank Φ ^ 2 + opEffectiveRank Ψ ^ 2) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1) :
    let B := (1 / (2 * (n : ℝ))) * (opEffectiveRank Φ ^ 2 + opEffectiveRank Ψ ^ 2) +
      Real.log (4 / δ) / (n : ℝ)
    let lam := 5 * ω * ‖Φ ⊗ₖ Ψ‖ * Real.sqrt (13 * B)
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam (sampleCov (fun i ↦ (X i ω').vec)) - Φ ⊗ₖ Ψ‖ ^ 2) ≤
      (75 / 2 : ℝ) * ω ^ 2 * ‖Φ ⊗ₖ Ψ‖ ^ 2 * (13 * B)} := by
  intro B lam
  let Φ₁ : Fin 1 → Matrix p p ℝ := fun _ ↦ Φ
  let Ψ₁ : Fin 1 → Matrix q q ℝ := fun _ ↦ Ψ
  have hsum_kron : (∑ j : Fin 1, Φ₁ j ⊗ₖ Ψ₁ j) = Φ ⊗ₖ Ψ := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hα_eq : priorAlpha Φ₁ = opEffectiveRank Φ ^ 2 := by
    rw [priorAlpha_def]
    have himg : (Finset.univ.image fun j : Fin 1 ↦ opEffectiveRank (Φ₁ j) ^ 2) =
        {opEffectiveRank Φ ^ 2} := by
      ext x; simp [Φ₁]
    rw [himg]
    exact le_antisymm
      (Finset.max'_le _ _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact sq_nonneg _
        · rw [Finset.mem_singleton.mp hy'])
      (Finset.le_max' _ _ (by simp))
  have hβ_eq : priorBeta Ψ₁ = opEffectiveRank Ψ ^ 2 := by
    rw [priorBeta_def]
    have himg : (Finset.univ.image fun j : Fin 1 ↦ opEffectiveRank (Ψ₁ j) ^ 2) =
        {opEffectiveRank Ψ ^ 2} := by
      ext x; simp [Ψ₁]
    rw [himg]
    exact le_antisymm
      (Finset.max'_le _ _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact sq_nonneg _
        · rw [Finset.mem_singleton.mp hy'])
      (Finset.le_max' _ _ (by simp))
  have hsum_op : (∑ j : Fin 1, ‖Φ₁ j‖ * ‖Ψ₁ j‖) = ‖Φ ⊗ₖ Ψ‖ := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact (l2_opNorm_kronecker Φ Ψ).symm
  have hsqrt_eq : Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ₁ + priorBeta Ψ₁) +
      13 * Real.log (4 / δ) / (n : ℝ)) = Real.sqrt (13 * B) := by
    rw [hα_eq, hβ_eq]; congr 1; dsimp only [B]; ring
  have hlam_eq : 5 * ω * (∑ j : Fin 1, ‖Φ₁ j‖ * ‖Ψ₁ j‖) *
      Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ₁ + priorBeta Ψ₁) +
        13 * Real.log (4 / δ) / (n : ℝ)) = lam := by
    rw [hsum_op, hsqrt_eq]
  have hmain := measureReal_frobenius_norm_sq_permutedNuclearLS_sub_le hn hX₀_meas hX₀_int hX_meas
    hX_indep hX_ident (fun _ ↦ hΦ) (fun _ ↦ hΨ) (by simpa [hsum_kron] using hSigma)
    (by simpa [hsum_kron] using hX₀_orlicz) hδ_pos hδ_lt
    (by rw [hα_eq, hβ_eq]; exact hdelta_cond) hlam_eq.le
  refine hmain.trans_eq ?_
  congr 1 with ω'
  have hrhs : 3 * lam ^ 2 * (Fintype.card (Fin 1) : ℝ) / 2 =
      (75 / 2 : ℝ) * ω ^ 2 * ‖Φ ⊗ₖ Ψ‖ ^ 2 * (13 * B) := by
    dsimp only [lam]
    rw [Fintype.card_fin, Nat.cast_one, mul_one, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by
        have hB_nn : 0 ≤ B := by
          dsimp only [B]
          have hlog : 0 ≤ Real.log (4 / δ) :=
            Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
          positivity
        positivity)]
    ring
  simp only [Set.mem_ofPred_eq]
  rw [hsum_kron, hrhs]

/-- **Tuning bound (Remark, Section 2, lines 336–350)**: if `lam` satisfies the upper tuning
inequality `lam ≤ C * ω * (∑ j, ‖Φ j‖ * ‖Ψ j‖) * √(13/(2n)(α + β) + 13 log(4/δ)/n)` with `0 ≤ C`,
then any Frobenius bound `‖permutedNuclearLS lam SigmaHat - Sigma‖_F ^ 2 ≤ 3 * lam ^ 2 * K / 2`
implies the explicit rate
`(3 / 2) * C ^ 2 * ω ^ 2 * K * (∑ j, ‖Φ j‖ * ‖Ψ j‖) ^ 2 * (13/(2n)(α + β) + 13 log(4/δ)/n)`. -/
theorem permutedNuclearLS_tuned_bound
    {K p q : Type*} [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    {n : ℕ} {ω δ C lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hB_nn : 0 ≤ (13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      13 * Real.log (4 / δ) / (n : ℝ))
    (hlam_upper : lam ≤ C * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
      Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)))
    {SigmaHat : Matrix (p × q) (p × q) ℝ}
    (hbound : (open scoped Matrix.Norms.Frobenius in
      ‖permutedNuclearLS lam SigmaHat - ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2) ≤
      3 * lam ^ 2 * (Fintype.card K : ℝ) / 2) :
    (open scoped Matrix.Norms.Frobenius in
      ‖permutedNuclearLS lam SigmaHat - ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2) ≤
    (3 / 2 : ℝ) * C ^ 2 * ω ^ 2 * (Fintype.card K : ℝ) *
      (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 *
      ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)) := by
  have hlam_sq : lam ^ 2 ≤ C ^ 2 * ω ^ 2 *
      (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 *
      ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
        13 * Real.log (4 / δ) / (n : ℝ)) := by
    have hsq := pow_le_pow_left₀ hlam_nn hlam_upper 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hB_nn] at hsq
    exact hsq
  calc (open scoped Matrix.Norms.Frobenius in
        ‖permutedNuclearLS lam SigmaHat - ∑ j : K, Φ j ⊗ₖ Ψ j‖ ^ 2)
      ≤ 3 * lam ^ 2 * (Fintype.card K : ℝ) / 2 := hbound
    _ = ((3 / 2 : ℝ) * (Fintype.card K : ℝ)) * lam ^ 2 := by ring
    _ ≤ ((3 / 2 : ℝ) * (Fintype.card K : ℝ)) * (C ^ 2 * ω ^ 2 *
          (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
            (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 *
          ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
            13 * Real.log (4 / δ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlam_sq (by positivity)
    _ = (3 / 2 : ℝ) * C ^ 2 * ω ^ 2 * (Fintype.card K : ℝ) *
          (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
            (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 *
          ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
            13 * Real.log (4 / δ) / (n : ℝ)) := by ring

end MainTheorem

/-! ### 3. Motivating Kronecker Rank-One Example (Example 1.1) -/

section KroneckerRankOneExample

open scoped Matrix.Norms.L2Operator

private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [show (fun a ↦ ∑ i ∈ insert x t, f i a) = fun a ↦ f x a + ∑ i ∈ t, f i a by
      ext a; exact Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Left marginal sample covariance `n⁻¹ • ∑ i, (X i)ᵀ * X i` (`\widehat{Φ}` in Example 1.1,
line 124). -/
noncomputable def sampleLeftCov {p q : Type*} [Fintype q] {n : ℕ}
    (X : Fin n → Matrix q p ℝ) : Matrix p p ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (X i)ᵀ * X i

/-- Right marginal sample covariance `n⁻¹ • ∑ i, X i * (X i)ᵀ` (`\widehat{Ψ}` in Example 1.1,
line 126). -/
noncomputable def sampleRightCov {p q : Type*} [Fintype p] {n : ℕ}
    (X : Fin n → Matrix q p ℝ) : Matrix q q ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, X i * (X i)ᵀ

/-- Unbiasedness of `sampleLeftCov` (Example 1.1, line 128, Leng & Pan 2018): when `n > 0` and
each `X i` has population covariance `𝔼[vec(X i) vec(X i)ᵀ] = Φ ⊗ₖ Ψ`, we have
`𝔼[sampleLeftCov X] = Ψ.trace • Φ`. -/
theorem integral_sampleLeftCov_eq_trace_mul
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype q]
    {P : Measure Ω}
    {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Matrix q p ℝ}
    (hX_int : ∀ (i : Fin n) (a b : p × q), Integrable (fun ω ↦ (X i ω).vec a * (X i ω).vec b) P)
    {Φ : Matrix p p ℝ} {Ψ : Matrix q q ℝ}
    (hSigma : ∀ (i : Fin n) (a b : p × q),
      (Φ ⊗ₖ Ψ) a b = ∫ ω, (X i ω).vec a * (X i ω).vec b ∂P) :
    ∀ u v : p, ∫ ω, sampleLeftCov (fun i ↦ X i ω) u v ∂P = (Ψ.trace • Φ) u v := by
  intro u v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_entry : ∀ ω, sampleLeftCov (fun i ↦ X i ω) u v =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : q, (X i ω).vec (u, k) * (X i ω).vec (v, k) := fun ω ↦ by
    simp [sampleLeftCov, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vec]
  simp_rw [h_entry]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_sum _ fun k _ ↦ hX_int i (u, k) (v, k)]
  have hterm : ∀ i : Fin n,
      (∫ ω, ∑ k : q, (X i ω).vec (u, k) * (X i ω).vec (v, k) ∂P) = (Ψ.trace • Φ) u v := fun i ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hX_int i (u, k) (v, k)]
    simp_rw [← hSigma i, kroneckerMap_apply]
    simp only [Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Unbiasedness of `sampleRightCov` (Example 1.1, line 128, Leng & Pan 2018): when `n > 0` and
each `X i` has population covariance `𝔼[vec(X i) vec(X i)ᵀ] = Φ ⊗ₖ Ψ`, we have
`𝔼[sampleRightCov X] = Φ.trace • Ψ`. -/
theorem integral_sampleRightCov_eq_trace_mul
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p]
    {P : Measure Ω}
    {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Matrix q p ℝ}
    (hX_int : ∀ (i : Fin n) (a b : p × q), Integrable (fun ω ↦ (X i ω).vec a * (X i ω).vec b) P)
    {Φ : Matrix p p ℝ} {Ψ : Matrix q q ℝ}
    (hSigma : ∀ (i : Fin n) (a b : p × q),
      (Φ ⊗ₖ Ψ) a b = ∫ ω, (X i ω).vec a * (X i ω).vec b ∂P) :
    ∀ u v : q, ∫ ω, sampleRightCov (fun i ↦ X i ω) u v ∂P = (Φ.trace • Ψ) u v := by
  intro u v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_entry : ∀ ω, sampleRightCov (fun i ↦ X i ω) u v =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : p, (X i ω).vec (k, u) * (X i ω).vec (k, v) := fun ω ↦ by
    simp [sampleRightCov, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vec]
  simp_rw [h_entry]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_sum _ fun k _ ↦ hX_int i (k, u) (k, v)]
  have hterm : ∀ i : Fin n,
      (∫ ω, ∑ k : p, (X i ω).vec (k, u) * (X i ω).vec (k, v) ∂P) = (Φ.trace • Ψ) u v := fun i ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hX_int i (k, u) (k, v)]
    simp_rw [← hSigma i, kroneckerMap_apply]
    simp only [Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Effective-rank sum identity in Example 1.1 (line 153): for nonzero matrices `Φ` and `Ψ`,
`‖Φ ⊗ₖ Ψ‖_op * (opEffectiveRank Φ + opEffectiveRank Ψ) = ‖Ψ‖_op * Φ.trace + ‖Φ‖_op * Ψ.trace`. -/
theorem norm_mul_opEffectiveRank_add_eq
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : Matrix p p ℝ} {Ψ : Matrix q q ℝ} (hΦ : Φ ≠ 0) (hΨ : Ψ ≠ 0) :
    ‖Φ ⊗ₖ Ψ‖ * (opEffectiveRank Φ + opEffectiveRank Ψ) =
      ‖Ψ‖ * Φ.trace + ‖Φ‖ * Ψ.trace := by
  rw [l2_opNorm_kronecker, mul_add]
  have h1 : (‖Φ‖ * ‖Ψ‖) * opEffectiveRank Φ = ‖Ψ‖ * Φ.trace := by
    calc (‖Φ‖ * ‖Ψ‖) * opEffectiveRank Φ
        = ‖Ψ‖ * (opEffectiveRank Φ * ‖Φ‖) := by ring
      _ = ‖Ψ‖ * Φ.trace := by rw [opEffectiveRank_mul_l2_opNorm hΦ]
  have h2 : (‖Φ‖ * ‖Ψ‖) * opEffectiveRank Ψ = ‖Φ‖ * Ψ.trace := by
    calc (‖Φ‖ * ‖Ψ‖) * opEffectiveRank Ψ
        = ‖Φ‖ * (opEffectiveRank Ψ * ‖Ψ‖) := by ring
      _ = ‖Φ‖ * Ψ.trace := by rw [opEffectiveRank_mul_l2_opNorm hΨ]
  rw [h1, h2]

/-- Effective-rank product identity in Example 1.1 (line 161): for nonzero matrices `Φ` and `Ψ`,
`‖Φ ⊗ₖ Ψ‖_op * (opEffectiveRank Φ * opEffectiveRank Ψ) = (Φ ⊗ₖ Ψ).trace`. -/
theorem norm_mul_opEffectiveRank_mul_eq
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : Matrix p p ℝ} {Ψ : Matrix q q ℝ} (hΦ : Φ ≠ 0) (hΨ : Ψ ≠ 0) :
    ‖Φ ⊗ₖ Ψ‖ * (opEffectiveRank Φ * opEffectiveRank Ψ) = (Φ ⊗ₖ Ψ).trace := by
  have hkron0 : Φ ⊗ₖ Ψ ≠ 0 := by
    intro h0
    have hn0 : ‖Φ ⊗ₖ Ψ‖ = 0 := by rw [h0, norm_zero]
    rw [l2_opNorm_kronecker, mul_eq_zero] at hn0
    rcases hn0 with h1 | h2
    · exact hΦ (norm_eq_zero.mp h1)
    · exact hΨ (norm_eq_zero.mp h2)
  rw [← opEffectiveRank_kronecker, mul_comm, opEffectiveRank_mul_l2_opNorm hkron0]

end KroneckerRankOneExample

/-! ### 4. Verified Counterexamples to Typographical Slips in `arXiv:2402.10032v1` -/

section ErrataCounterexamples

/-- **Counterexample to `\eqref{eq:ro_sigma_rank}` (Section 3, lines 382–390)**:
the paper claims `rank(R(∑_{j=1}^K Φ_j ⊗ Ψ_j)) = K` for arbitrary positive-semidefinite terms
`Φ_j, Ψ_j`. For `K = 2`, `p = q = 1`, and `Φ₁ = Φ₂ = Ψ₁ = Ψ₂ = [1]` (all positive definite),
`R(Σ) = [2]` has algebraic rank `1 < 2 = K` (only `rank(R(Σ)) ≤ K` holds in general). -/
theorem exists_counterexample_ro_sigma_rank_eq :
    ∃ (Φ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (Ψ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, (Φ j).PosDef) ∧ (∀ j, (Ψ j).PosDef) ∧
      (rearrangement (∑ j : Fin 2, Φ j ⊗ₖ Ψ j)).rank < Fintype.card (Fin 2) := by
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨fun _ ↦ I1, fun _ ↦ I1, fun _ ↦ Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one, ?_⟩
  have hle : (rearrangement (∑ j : Fin 2, I1 ⊗ₖ I1)).rank ≤ Fintype.card (Fin 1 × Fin 1) :=
    Matrix.rank_le_card_height _
  simpa [Fintype.card_prod] using lt_of_le_of_lt hle (by decide : 1 < 2)

/-- **Counterexample to Step 4 (Section 4, lines 637–643)**:
substituting `ν = √B / (ω √13 S)` into `ν ‖R(Σ̂ - Σ)‖ ≤ 13 ω² ν² S² + B = 2 B` yields
`‖R(Σ̂ - Σ)‖ ≤ 2 ω S √(13 B)`, strictly larger than `ω S √(13 B)` written on line 642 whenever
`ω > 0`, `S > 0`, and `B > 0`. -/
theorem exists_counterexample_step4_factor_two {ω S B : ℝ}
    (hω : 0 < ω) (hS : 0 < S) (hB : 0 < B) :
    let ν := Real.sqrt B / (ω * Real.sqrt 13 * S)
    ω * S * Real.sqrt (13 * B) < (13 * ω ^ 2 * ν ^ 2 * S ^ 2 + B) / ν := by
  intro ν
  have h13 : (0 : ℝ) < 13 := by norm_num
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hnum : 13 * ω ^ 2 * ν ^ 2 * S ^ 2 + B = 2 * B := by
    dsimp only [ν]
    rw [div_pow, Real.sq_sqrt hB.le, mul_pow, mul_pow, Real.sq_sqrt h13.le]
    field_simp [hω.ne', hS.ne']
    ring
  have hB_eq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB.le).symm
  rw [hnum]
  have hval : (2 * B) / ν = 2 * ω * S * Real.sqrt (13 * B) := by
    dsimp only [ν]
    rw [Real.sqrt_mul h13.le]
    calc (2 * B) / (Real.sqrt B / (ω * Real.sqrt 13 * S))
        = 2 * ω * S * Real.sqrt 13 * (B / Real.sqrt B) := by
          field_simp [hω.ne', hS.ne', (Real.sqrt_pos.mpr hB).ne']
      _ = 2 * ω * S * Real.sqrt 13 * ((Real.sqrt B * Real.sqrt B) / Real.sqrt B) := by
          conv_lhs => enter [2, 1]; rw [hB_eq]
      _ = 2 * ω * S * (Real.sqrt 13 * Real.sqrt B) := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hB).ne']; ring
  rw [hval]
  have hpos : 0 < ω * S * Real.sqrt (13 * B) := by positivity
  linarith

/-- **Counterexample to Appendix F (`\eqref{eq:fr_norm_3_bound}`, line 1069)**:
line 1069 reverses the inequality sign and claims
`ℙ(‖(∑_j ‖Φ_j‖ Ψ_j)^{1/2} Y (∑_j ‖Φ_j‖ Ψ_j)^{1/2}‖_F^2 ≤ (4/β)(∑_j ‖Φ_j‖ Tr(Ψ_j))^2) ≤ 1/4`.
For `K = p = q = 1`, `Φ₁ = Ψ₁ = [1]`, `β = 1`, the marginal probability under `priorRight 1` is at
least `3/4 > 1/4` by Markov's inequality, strictly refuting `≤ 1/4`. -/
theorem exists_counterexample_appendix_f_ineq_direction :
    ∃ (Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (Ψ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (β : ℝ),
      (∀ j, (Φ j).PosSemidef) ∧ (∀ j, (Ψ j).PosSemidef) ∧ 0 < β ∧
      let A_Ψ := ∑ j : Fin 1, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
      (1 / 4 : ℝ) < (priorRight β).real {Y : Matrix (Fin 1) (Fin 1) ℝ |
        (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt A_Ψ * Y * CFC.sqrt A_Ψ‖ ^ 2) ≤
          (4 / β) * (∑ j : Fin 1,
            (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2} := by
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ I1
  refine ⟨Φ, Φ, 1, fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one, zero_lt_one, ?_⟩
  intro A_Ψ
  have h1_op : (open scoped Matrix.Norms.L2Operator in ‖I1‖) = 1 := by
    open scoped Matrix.Norms.L2Operator in simp [I1]
  have hA_eq : A_Ψ = I1 := by
    dsimp only [A_Ψ, Φ]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1_op, one_smul]
  have hrhs_eq : (4 / (1 : ℝ)) * (∑ j : Fin 1,
      (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Φ j).trace) ^ 2 = 4 := by
    dsimp only [Φ]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1_op]
    simp [I1]
  have hset_eq : {Y : Matrix (Fin 1) (Fin 1) ℝ |
      (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt A_Ψ * Y * CFC.sqrt A_Ψ‖ ^ 2) ≤
        (4 / (1 : ℝ)) * (∑ j : Fin 1,
          (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Φ j).trace) ^ 2} =
      {Y : Matrix (Fin 1) (Fin 1) ℝ | Y 0 0 ^ 2 ≤ 4} := by
    ext Y
    simp only [Set.mem_ofPred_eq, hA_eq, hrhs_eq]
    open scoped Matrix.Norms.Frobenius in
    rw [CFC.sqrt_one, one_mul, mul_one, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hs : ∑ i : Fin 1, ∑ j : Fin 1, ‖Y i j‖ ^ (2 : ℝ) = Y 0 0 ^ 2 := by
      simp [Real.norm_eq_abs]
    rw [hs, Real.sq_sqrt (sq_nonneg _)]
  rw [hset_eq]
  have hmeas : MeasurableSet {Y : Matrix (Fin 1) (Fin 1) ℝ | Y 0 0 ^ 2 ≤ 4} :=
    measurableSet_le ((Matrix.measurable_apply (i := 0) (j := 0)).pow_const 2) measurable_const
  have hcompl_set : {Y : Matrix (Fin 1) (Fin 1) ℝ | Y 0 0 ^ 2 ≤ 4}ᶜ =
      {Y : Matrix (Fin 1) (Fin 1) ℝ | 4 < Y 0 0 ^ 2} := by
    ext Y; simp [not_le]
  have hmap_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦
      (Real.sqrt 1)⁻¹ • Matrix.of fun i j : Fin 1 ↦ x.ofLp (j, i)) :=
    measurable_matrix fun i j ↦ measurable_const.mul
      ((measurable_pi_apply (j, i)).comp (WithLp.measurable_ofLp 2 _))
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ x.ofLp (0, 0)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin 1))) := by
    simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin 1)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0, 0)) 2 (by simp)
  have hint_sq : Integrable (fun Y : Matrix (Fin 1) (Fin 1) ℝ ↦ Y 0 0 ^ 2) (priorRight 1) := by
    rw [priorRight_def, integrable_map_measure
      ((Matrix.measurable_apply (i := 0) (j := 0)).pow_const 2).aestronglyMeasurable
      hmap_meas.aemeasurable]
    simpa [Function.comp_def, Matrix.smul_apply, Matrix.of_apply] using hmem.integrable_sq
  have hint_val : ∫ Y : Matrix (Fin 1) (Fin 1) ℝ, Y 0 0 ^ 2 ∂(priorRight 1) = 1 := by
    rw [priorRight_def, integral_map hmap_meas.aemeasurable
      ((Matrix.measurable_apply (i := 0) (j := 0)).pow_const 2).aestronglyMeasurable]
    have hcov := covariance_eval_multivariateGaussian (ι := Fin 1 × Fin 1) (μ := 0)
      Matrix.PosSemidef.one (0, 0) (0, 0)
    rw [multivariateGaussian_zero_one] at hcov
    have hm : ∫ x : EuclideanSpace ℝ (Fin 1 × Fin 1), x.ofLp (0, 0)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin 1))) = 0 := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ x.ofLp (0, 0)) =
        EuclideanSpace.proj (𝕜 := ℝ) (0, 0) by ext; rfl]
      exact integral_strongDual_stdGaussian _
    rw [covariance_eq_sub hmem hmem, hm, mul_zero, sub_zero] at hcov
    simpa [Function.comp_def, Matrix.smul_apply, Matrix.of_apply, sq] using hcov
  have hmarkov : (priorRight 1).real {Y : Matrix (Fin 1) (Fin 1) ℝ | 4 ≤ Y 0 0 ^ 2} ≤ 1 / 4 := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun Y : Matrix (Fin 1) (Fin 1) ℝ ↦ sq_nonneg (Y 0 0)) hint_sq (4 : ℝ)
    rw [hint_val] at hm
    linarith
  have hgt_le : (priorRight 1).real {Y : Matrix (Fin 1) (Fin 1) ℝ | 4 < Y 0 0 ^ 2} ≤
      (priorRight 1).real {Y : Matrix (Fin 1) (Fin 1) ℝ | 4 ≤ Y 0 0 ^ 2} :=
    measureReal_mono (fun _ h ↦ by rw [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)
      (measure_ne_top _ _)
  have hcompl_real := measureReal_compl hmeas (μ := priorRight 1)
  rw [probReal_univ, hcompl_set] at hcompl_real
  linarith

end ErrataCounterexamples

end Papers.arxiv_2402_10032

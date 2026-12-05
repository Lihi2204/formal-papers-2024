module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14518.BennettPoisson
public import Papers.arxiv_2407_14518.Majorization
public import Papers.arxiv_2407_14518.SingleRowMGF
public import Papers.arxiv_2407_14518.SingleRowMoments
public import Papers.arxiv_2407_14518.SparseMatrixModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Main Theorem: Sub-Poisson Tail and Embedding Dimension Bound for Sparse JLT

Formalizes Section 3.4 (Aggregating Bounds) and Theorem 1 of Maciej Skórski, *"Modern Analysis
of Sparse Random Projections"*
(`arXiv:2407.14518v1`), verified under standard Lean axioms:

- **Log-MGF bound for the scaled surrogate row sum**: `log_mgf_sum_singleRowZ_div_le`, bounding
  `Real.log (mgf ((∑ k, singleRowZ x (ω k)) / s) (iidRowSurrogateMeasure m n p _) t)` by
  `2 * m * p ^ 2 * ProbabilityTheory.bennettPhi (50 * (t / s)) / 50 ^ 2`.
- **Two-sided sub-Poisson tail bounds for the sparse JLT quadratic form**:
  `sparseJLT_quadForm_ge_le` and `sparseJLT_quadForm_le_neg_le`, showing that both upper and lower
  tails of `∑ k, rowOffDiagQuad s ω k x` at level `eps` are bounded by
  `Real.exp (-(m * eps ^ 2 / 4) * bennettH (25 * eps / p))`.
- **Main theorem**:
  `sparseJLT_nearly_isometric` (together with its existential form
  `exists_sparseJLT_nearly_isometric`), proving that for any `delta > 0`, `eps > 0`, `1 ≤ s`,
  `1 ≤ m` with `p = s / m ≤ 1 / 30`, `eps ≤ p * Real.log (1 / (2 * p))`, and
  `m ≥ (4 * Real.log (2 / delta) / eps ^ 2) * (bennettH (25 * eps / p))⁻¹`, the sparse
  Johnson–Lindenstrauss linear map `Φ_{A(ω)}` satisfies
  `P { (1 - eps) ‖x‖² ≤ ‖Φ_{A(ω)} x‖² ≤ (1 + eps) ‖x‖² } ≥ 1 - delta` for every
  `x : EuclideanSpace ℝ (Fin n)`.
- **Joint intended-domain non-vacuity**: `sparseJLT_joint_hypotheses_inhabited`, exhibiting
  concrete dimensionality-reducing parameters (`n = 200000 > m = 150000`, `s = 5000`,
  `eps = 1 / 30`, `delta = 1 / 10`) that simultaneously satisfy all hypotheses of Theorem 1 on
  a non-basis vector `EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1`.
-/

public section

namespace Papers.arxiv_2407_14518

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators

/-! ### Step 4: Log-MGF and Tail Aggregation -/

section Aggregation

/-- **Log-MGF bound for the normalized i.i.d. row-surrogate sum** (Section 3.4):
for `1 ≤ s ≤ m`, `p = s / m ≤ 1 / 30`, `0 < t ≤ s * Real.log (1 / (2 * p)) / 2`, and a unit
vector `x`,
`log 𝔼[exp(t · (Z₁ + ⋯ + Z_m) / s)] ≤ 2 * m * p ^ 2 * bennettPhi (50 * (t / s)) / 50 ^ 2`. -/
theorem log_mgf_sum_singleRowZ_div_le {m n s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ (s : ℝ) * (Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))) / 2))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30) :
    Real.log
        (ProbabilityTheory.mgf
          (fun ω : Fin m → RowSurrogateOutcome n ↦ (∑ k : Fin m, singleRowZ x (ω k)) / (s : ℝ))
          (iidRowSurrogateMeasure m n ⟨(s : ℝ) / (m : ℝ), by positivity⟩
            (div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)))
          t) ≤
      2 * (m : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 2 *
        ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsm)
  let p : ℝ≥0 := ⟨(s : ℝ) / (m : ℝ), div_nonneg hs_pos.le hm_pos.le⟩
  have hp_val : (p : ℝ) = (s : ℝ) / (m : ℝ) := rfl
  have hp0 : 0 < (p : ℝ) := div_pos hs_pos hm_pos
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hsm) hm_pos.le
  have hts0 : 0 < t / (s : ℝ) := div_pos ht0 hs_pos
  have hts_le : t / (s : ℝ) ≤ Real.log (1 / (2 * (p : ℝ))) / 2 := by
    rw [hp_val]
    exact (div_le_iff₀ hs_pos).mpr (by simpa [mul_comm] using ht)
  have hmgf_single := mgf_singleRowZ_le_exp_bennettPhi (n := n) (p := p) hp0 hp hts0 hts_le hx
  have hmgf_single_pos :
      0 < ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1) (t / (s : ℝ)) :=
    ProbabilityTheory.mgf_pos
      (Integrable.of_finite (μ := rowSurrogateMeasure n p hp1))
  have hmgf_pow_pos :
      0 < (ProbabilityTheory.mgf (singleRowZ x)
        (rowSurrogateMeasure n p hp1) (t / (s : ℝ))) ^ m :=
    pow_pos hmgf_single_pos m
  have hlog_single :
      Real.log
          (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1) (t / (s : ℝ))) ≤
        2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2 := by
    calc
      Real.log
          (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1) (t / (s : ℝ)))
        ≤ Real.log
            (Real.exp
              (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2)) :=
          Real.log_le_log hmgf_single_pos hmgf_single
      _ = 2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2 :=
          Real.log_exp _
  rw [mgf_sum_singleRowZ_div m n s p hp1 x t, Real.log_pow]
  calc
    (m : ℝ) *
        Real.log
          (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1) (t / (s : ℝ)))
      ≤ (m : ℝ) *
          (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_single hm_pos.le
    _ = 2 * (m : ℝ) * ((s : ℝ) / (m : ℝ)) ^ 2 *
          ProbabilityTheory.bennettPhi (50 * (t / (s : ℝ))) / 50 ^ 2 := by
        rw [hp_val]
        ring

private lemma sparseJLT_signed_quadForm_ge_le {m n s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {eps : ℝ} (heps0 : 0 < eps)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30)
    (heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) (sgn : ℝ)
    (hsgn : |sgn| = 1) :
    (sparseJLTMeasure m n s).real
        {ω : SparseJLTOutcome m n s | eps ≤ sgn * ∑ k : Fin m, rowOffDiagQuad s ω k x} ≤
      Real.exp (-((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsm)
  let p : ℝ≥0 := ⟨(s : ℝ) / (m : ℝ), div_nonneg hs_pos.le hm_pos.le⟩
  have hp_val : (p : ℝ) = (s : ℝ) / (m : ℝ) := rfl
  have hp0 : 0 < (p : ℝ) := div_pos hs_pos hm_pos
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hsm) hm_pos.le
  have : IsProbabilityMeasure (sparseJLTMeasure m n s) :=
    isProbabilityMeasure_sparseJLTMeasure_of_le hsm
  let vSq : ℝ := 2 / (m : ℝ)
  let K' : ℝ := 50 / (s : ℝ)
  have hvSq : 0 < vSq := by
    dsimp only [vSq]
    positivity
  have hK' : 0 < K' := by
    dsimp only [K']
    positivity
  have hratio : K' * eps / vSq = 50 * eps / (2 * (p : ℝ)) := by
    rw [hp_val]
    dsimp only [K', vSq]
    field_simp [hs_pos.ne', hm_pos.ne']
  have hratio25 : K' * eps / vSq = 25 * eps / ((s : ℝ) / (m : ℝ)) := by
    rw [hratio, hp_val]
    ring
  let tStar' : ℝ := Real.log (1 + K' * eps / vSq) / K'
  have htilt := optimalTilt_pos_and_le_half_log hp0 (by norm_num : (0 : ℝ) < 50) heps0 heps
  have htStar_eq : tStar' / (s : ℝ) = Real.log (1 + 50 * eps / (2 * (p : ℝ))) / 50 := by
    dsimp only [tStar']
    rw [hratio]
    dsimp only [K']
    field_simp [hs_pos.ne']
  have htStar_div_pos : 0 < tStar' / (s : ℝ) := by
    rw [htStar_eq]
    exact htilt.1
  have htStar_div_le : tStar' / (s : ℝ) ≤ Real.log (1 / (2 * (p : ℝ))) / 2 := by
    rw [htStar_eq]
    exact htilt.2
  have htStar'_nonneg : 0 ≤ tStar' := (div_pos_iff_of_pos_right hs_pos).mp htStar_div_pos |>.le
  have habs_tilt : |tStar' * sgn| / (s : ℝ) = tStar' / (s : ℝ) := by
    rw [abs_mul, abs_of_nonneg htStar'_nonneg, hsgn, mul_one]
  have hmgf_single :=
    mgf_singleRowZ_le_exp_bennettPhi (n := n) (p := p) hp0 hp htStar_div_pos htStar_div_le hx
  have hmgf_single_nonneg :
      0 ≤ ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1) (tStar' / (s : ℝ)) :=
    ProbabilityTheory.mgf_nonneg
  have hmgf_bound :
      ProbabilityTheory.mgf
          (fun ω ↦ sgn * ∑ k : Fin m, rowOffDiagQuad s ω k x) (sparseJLTMeasure m n s) tStar' ≤
        Real.exp (vSq * ProbabilityTheory.bennettPhi (K' * tStar') / K' ^ 2) := by
    have hmgf_rewrite :
        ProbabilityTheory.mgf
            (fun ω ↦ sgn * ∑ k : Fin m, rowOffDiagQuad s ω k x) (sparseJLTMeasure m n s) tStar' =
          ProbabilityTheory.mgf
            (fun ω ↦ ∑ k : Fin m, rowOffDiagQuad s ω k x)
            (sparseJLTMeasure m n s) (tStar' * sgn) := by
      simp only [ProbabilityTheory.mgf, mul_assoc]
    rw [hmgf_rewrite]
    calc
      ProbabilityTheory.mgf
          (fun ω ↦ ∑ k : Fin m, rowOffDiagQuad s ω k x) (sparseJLTMeasure m n s) (tStar' * sgn)
        ≤ (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1)
            (|tStar' * sgn| / (s : ℝ))) ^ m :=
          mgf_quadraticForm_le_surrogate_pow hs hsm x (tStar' * sgn)
      _ = (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp1)
            (tStar' / (s : ℝ))) ^ m := by
          rw [habs_tilt]
      _ ≤ (Real.exp
            (2 * (p : ℝ) ^ 2 * ProbabilityTheory.bennettPhi (50 * (tStar' / (s : ℝ))) / 50 ^ 2)) ^
            m :=
          pow_le_pow_left₀ hmgf_single_nonneg hmgf_single m
      _ = Real.exp
            ((m : ℝ) * (2 * (p : ℝ) ^ 2 *
              ProbabilityTheory.bennettPhi (50 * (tStar' / (s : ℝ))) / 50 ^ 2)) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (vSq * ProbabilityTheory.bennettPhi (K' * tStar') / K' ^ 2) := by
          congr 1
          have harg : 50 * (tStar' / (s : ℝ)) = K' * tStar' := by
            dsimp only [K']
            ring
          rw [harg, hp_val]
          dsimp only [vSq, K']
          field_simp [hs_pos.ne', hm_pos.ne']
  have hchernoff :=
    measureReal_ge_le_exp_neg_bennettH_of_mgf_at hvSq hK' heps0
      (Integrable.of_finite (μ := sparseJLTMeasure m n s)) hmgf_bound
  refine hchernoff.trans_eq ?_
  congr 1
  rw [hratio25]
  dsimp only [vSq]
  field_simp [hm_pos.ne']
  ring

/-- **Upper-tail sub-Poisson bound for the sparse JLT quadratic form** (Section 3.4):
for `1 ≤ s ≤ m`, `p = s / m ≤ 1 / 30`, `0 < eps ≤ p * Real.log (1 / (2 * p))`, and a unit vector
`x`,
`(sparseJLTMeasure m n s).real {ω | eps ≤ ∑ k, rowOffDiagQuad s ω k x} ≤
  Real.exp (-(m * eps ^ 2 / 4) * bennettH (25 * eps / p))`. -/
theorem sparseJLT_quadForm_ge_le {m n s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {eps : ℝ} (heps0 : 0 < eps)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30)
    (heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    (sparseJLTMeasure m n s).real
        {ω : SparseJLTOutcome m n s | eps ≤ ∑ k : Fin m, rowOffDiagQuad s ω k x} ≤
      Real.exp (-((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ)))) := by
  simpa using sparseJLT_signed_quadForm_ge_le hs hsm heps0 hp heps hx 1 (by norm_num)

/-- **Lower-tail sub-Poisson bound for the sparse JLT quadratic form** (Section 3.4):
for `1 ≤ s ≤ m`, `p = s / m ≤ 1 / 30`, `0 < eps ≤ p * Real.log (1 / (2 * p))`, and a unit vector
`x`,
`(sparseJLTMeasure m n s).real {ω | ∑ k, rowOffDiagQuad s ω k x ≤ -eps} ≤
  Real.exp (-(m * eps ^ 2 / 4) * bennettH (25 * eps / p))`. -/
theorem sparseJLT_quadForm_le_neg_le {m n s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {eps : ℝ} (heps0 : 0 < eps)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30)
    (heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    (sparseJLTMeasure m n s).real
        {ω : SparseJLTOutcome m n s | ∑ k : Fin m, rowOffDiagQuad s ω k x ≤ -eps} ≤
      Real.exp (-((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ)))) := by
  have hset :
      ({ω : SparseJLTOutcome m n s | ∑ k : Fin m, rowOffDiagQuad s ω k x ≤ -eps} :
          Set (SparseJLTOutcome m n s)) =
        {ω : SparseJLTOutcome m n s | eps ≤ (-1 : ℝ) * ∑ k : Fin m, rowOffDiagQuad s ω k x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, neg_one_mul]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact sparseJLT_signed_quadForm_ge_le hs hsm heps0 hp heps hx (-1) (by norm_num)

end Aggregation

/-! ### Main Theorem -/

section MainTheorem

/-- **Theorem 1 (Poisson Tails of Sparse Johnson–Lindenstrauss Lemma, `\label{thm:main}` and
`\label{eq:high_prob_JL}`)**:
For any confidence `delta > 0`, distortion `eps > 0`, integer sparsity `1 ≤ s`, and embedding
dimension `1 ≤ m` with `p = s / m ≤ 1 / 30`, `eps ≤ p * log (1 / (2 * p))`, and
`m ≥ (4 * log (2 / delta) / eps ^ 2) * (bennettH (25 * eps / p))⁻¹`,
the random sparse projection `Φ_{A(ω)}` (`sparseJLTLinearMap s ω` under `sparseJLTMeasure m n s`)
satisfies
`P { (1 - eps) * ‖x‖ ^ 2 ≤ ‖Φ_{A(ω)} x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2 } ≥ 1 - delta`
for every vector `x : EuclideanSpace ℝ (Fin n)`. -/
theorem sparseJLT_nearly_isometric {m n s : ℕ} {delta eps : ℝ}
    (hdelta : 0 < delta) (heps0 : 0 < eps) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30)
    (heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))))
    (hdim : (4 * Real.log (2 / delta) / eps ^ 2) *
      (bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))⁻¹ ≤ (m : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    1 - delta ≤
      (sparseJLTMeasure m n s).real
        {ω : SparseJLTOutcome m n s |
          (1 - eps) * ‖x‖ ^ 2 ≤ ‖sparseJLTLinearMap s ω x‖ ^ 2 ∧
            ‖sparseJLTLinearMap s ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2} := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm : s ≤ m := by
    have hsm_real : (s : ℝ) ≤ (m : ℝ) := by
      have hdiv : (s : ℝ) / (m : ℝ) ≤ 1 := hp.trans (by norm_num)
      exact (div_le_one hm_pos).mp hdiv
    exact Nat.cast_le.mp hsm_real
  have : IsProbabilityMeasure (sparseJLTMeasure m n s) :=
    isProbabilityMeasure_sparseJLTMeasure_of_le hsm
  by_cases hx0 : x = 0
  · subst hx0
    have huniv :
        ({ω : SparseJLTOutcome m n s |
          (1 - eps) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
            ‖sparseJLTLinearMap s ω 0‖ ^ 2 ∧
          ‖sparseJLTLinearMap s ω 0‖ ^ 2 ≤
            (1 + eps) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2} :
            Set (SparseJLTOutcome m n s)) = Set.univ := by
      ext ω
      simp
    rw [huniv, MeasureTheory.probReal_univ]
    linarith
  · by_cases hdelta2 : 2 ≤ delta
    · have hnonneg :
          0 ≤ (sparseJLTMeasure m n s).real
            {ω : SparseJLTOutcome m n s |
              (1 - eps) * ‖x‖ ^ 2 ≤ ‖sparseJLTLinearMap s ω x‖ ^ 2 ∧
                ‖sparseJLTLinearMap s ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2} :=
        MeasureTheory.measureReal_nonneg
      linarith
    · push Not at hdelta2
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hnorm_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
      let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hx0
      have hu_sq_sum : ∑ i : Fin n, u i ^ 2 = 1 := by
        have h1 : ‖u‖ ^ 2 = ∑ i : Fin n, u i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [hu_norm, one_pow] at h1
        exact h1.symm
      have hscale :
          ∀ ω : SparseJLTOutcome m n s,
            ‖sparseJLTLinearMap s ω x‖ ^ 2 = ‖x‖ ^ 2 * ‖sparseJLTLinearMap s ω u‖ ^ 2 := by
        intro ω
        have hlin : sparseJLTLinearMap s ω u = ‖x‖⁻¹ • sparseJLTLinearMap s ω x := by
          dsimp only [u]
          exact map_smul (sparseJLTLinearMap s ω) ‖x‖⁻¹ x
        have hnorm_u : ‖sparseJLTLinearMap s ω u‖ = ‖x‖⁻¹ * ‖sparseJLTLinearMap s ω x‖ := by
          rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
        rw [hnorm_u]
        field_simp [hnorm_pos.ne']
      let good : Set (SparseJLTOutcome m n s) :=
        {ω | (1 - eps) * ‖x‖ ^ 2 ≤ ‖sparseJLTLinearMap s ω x‖ ^ 2 ∧
          ‖sparseJLTLinearMap s ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2}
      let badNeg : Set (SparseJLTOutcome m n s) :=
        {ω | ∑ k : Fin m, rowOffDiagQuad s ω k u ≤ -eps}
      let badPos : Set (SparseJLTOutcome m n s) :=
        {ω | eps ≤ ∑ k : Fin m, rowOffDiagQuad s ω k u}
      have hsub : goodᶜ ⊆ badNeg ∪ badPos := by
        intro ω hω
        simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
        have hquad := norm_sq_sparseJLTLinearMap_sub hs ω u
        rw [hu_norm, one_pow] at hquad
        rcases hω with hlt | hgt
        · left
          simp only [badNeg, Set.mem_ofPred_eq]
          rw [hscale ω] at hlt
          have hlt_u : ‖sparseJLTLinearMap s ω u‖ ^ 2 < 1 - eps := by
            nlinarith
          linarith
        · right
          simp only [badPos, Set.mem_ofPred_eq]
          rw [hscale ω] at hgt
          have hgt_u : 1 + eps < ‖sparseJLTLinearMap s ω u‖ ^ 2 := by
            nlinarith
          linarith
      have hcompl :
          (sparseJLTMeasure m n s).real goodᶜ ≤
            (sparseJLTMeasure m n s).real badNeg + (sparseJLTMeasure m n s).real badPos := by
        calc
          (sparseJLTMeasure m n s).real goodᶜ
            ≤ (sparseJLTMeasure m n s).real (badNeg ∪ badPos) :=
              MeasureTheory.measureReal_mono hsub
          _ ≤ (sparseJLTMeasure m n s).real badNeg + (sparseJLTMeasure m n s).real badPos :=
              MeasureTheory.measureReal_union_le badNeg badPos
      have hneg_le := sparseJLT_quadForm_le_neg_le hs hsm heps0 hp heps hu_sq_sum
      have hpos_le := sparseJLT_quadForm_ge_le hs hsm heps0 hp heps hu_sq_sum
      have hp_pos : 0 < (s : ℝ) / (m : ℝ) := div_pos hs_pos hm_pos
      have hh_pos : 0 < bennettH (25 * eps / ((s : ℝ) / (m : ℝ))) :=
        bennettH_pos (by positivity)
      have hexp_le :
          Real.exp (-((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ)))) ≤
            delta / 2 := by
        have hscale_pos : 0 < (eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ))) := by
          positivity
        have hlog_le :
            Real.log (2 / delta) ≤
              ((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_right hdim hscale_pos.le
          have hcancel :
              (4 * Real.log (2 / delta) / eps ^ 2) *
                  (bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))⁻¹ *
                  ((eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ)))) =
                Real.log (2 / delta) := by
            field_simp [heps0.ne']
            exact mul_div_cancel_right₀ _ (bennettH_pos (by positivity)).ne'
          linarith
        calc
          Real.exp (-((m : ℝ) * eps ^ 2 / 4) * bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))
            ≤ Real.exp (-Real.log (2 / delta)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (2 / delta)))⁻¹ := Real.exp_neg _
          _ = (2 / delta)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = delta / 2 := inv_div 2 delta
      have hprob_compl :
          (sparseJLTMeasure m n s).real goodᶜ = 1 - (sparseJLTMeasure m n s).real good := by
        rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub MeasurableSet.of_discrete,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      change 1 - delta ≤ (sparseJLTMeasure m n s).real good
      linarith

/-- **Existential formulation of Theorem 1**:
for any `delta > 0`, `eps > 0`, `1 ≤ s`, and `1 ≤ m` satisfying `p = s / m ≤ 1 / 30`,
`eps ≤ p * log (1 / (2 * p))`, and
`m ≥ (4 * log (2 / delta) / eps ^ 2) * (bennettH (25 * eps / p))⁻¹`,
there exists a probability space `(Ω, μ)` and a measurable random sparse `m × n` projection
matrix `A` (having exactly `s` nonzero entries of magnitude `1 / √s` in every column) whose
induced linear map `Φ ω x k = ∑ j, A ω k j * x j` satisfies
`μ.real {ω | (1 - eps) * ‖x‖ ^ 2 ≤ ‖Φ ω x‖ ^ 2 ∧ ‖Φ ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2}`
is at least `1 - delta` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_sparseJLT_nearly_isometric {m n s : ℕ} {delta eps : ℝ}
    (hdelta : 0 < delta) (heps0 : 0 < eps) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30)
    (heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))))
    (hdim : (4 * Real.log (2 / delta) / eps ^ 2) *
      (bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))⁻¹ ≤ (m : ℝ)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Matrix (Fin m) (Fin n) ℝ)
      (Φ : Ω → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      (∀ ω x k, Φ ω x k = ∑ j : Fin n, A ω k j * x j) ∧
      (∀ k j, Measurable fun ω ↦ A ω k j) ∧
      (∀ ω j, (Finset.univ.filter fun k : Fin m ↦ A ω k j ≠ 0).card = s) ∧
      (∀ ω k j, A ω k j = 0 ∨ |A ω k j| = 1 / Real.sqrt (s : ℝ)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        1 - delta ≤
          μ.real {ω : Ω |
            (1 - eps) * ‖x‖ ^ 2 ≤ ‖Φ ω x‖ ^ 2 ∧
              ‖Φ ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2} := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm : s ≤ m :=
    Nat.cast_le.mp ((div_le_one hm_pos).mp (hp.trans (by norm_num)))
  refine ⟨SparseJLTOutcome m n s, inferInstance, sparseJLTMeasure m n s,
    isProbabilityMeasure_sparseJLTMeasure_of_le hsm,
    sparseJLTMatrix s, sparseJLTLinearMap s,
    (fun ω x k ↦ sparseJLTLinearMap_apply s ω x k),
    (fun _ _ ↦ Measurable.of_discrete), ?_, ?_,
    sparseJLT_nearly_isometric hdelta heps0 hs hm hp heps hdim⟩
  · intro ω j
    have hfilt :
        (Finset.univ.filter fun k : Fin m ↦ sparseJLTMatrix s ω k j ≠ 0) = (ω.support j).1 := by
      ext k
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, sparseJLTMatrix_apply, ne_eq]
      by_cases hk : k ∈ (ω.support j).1
      · simp only [rowSelected_of_mem hk, mul_one, mul_eq_zero, one_div, inv_eq_zero,
          Real.sqrt_eq_zero, Nat.cast_nonneg, not_or, hk, iff_true]
        refine ⟨hs_pos.ne', ?_⟩
        cases ω.sign k j <;> norm_num
      · simp [hk]
    rw [hfilt]
    exact (ω.support j).2
  · intro ω k j
    rw [sparseJLTMatrix_apply]
    by_cases hk : k ∈ (ω.support j).1
    · right
      rw [rowSelected_of_mem hk, mul_one, abs_mul, abs_rademacherVal, mul_one]
      exact abs_of_pos (by positivity)
    · left
      rw [rowSelected_of_notMem hk, mul_zero, zero_mul]

end MainTheorem

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint satisfiability of Theorem 1's hypotheses on a dimensionality-reducing instance**:
for `m = 150000 < n = 200000`, `s = 5000` (`p = 1 / 30`), `eps = 1 / 30`, and `delta = 1 / 10`, all
hypotheses of Theorem 1 are simultaneously satisfied and yield a nontrivial probability lower bound
`9 / 10 ≤ P { ... }` on the non-axis-aligned vector
`EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1`. -/
theorem sparseJLT_joint_hypotheses_inhabited :
    let m : ℕ := 150000
    let n : ℕ := 200000
    let s : ℕ := 5000
    let delta : ℝ := 1 / 10
    let eps : ℝ := 1 / 30
    let x : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    0 < delta ∧ 0 < eps ∧ 1 ≤ s ∧ 1 ≤ m ∧ m < n ∧ x ≠ 0 ∧
      (∃ i j : Fin n, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0) ∧
      (s : ℝ) / (m : ℝ) ≤ 1 / 30 ∧
      eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))) ∧
      (4 * Real.log (2 / delta) / eps ^ 2) *
        (bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))⁻¹ ≤ (m : ℝ) ∧
      1 - delta ≤
        (sparseJLTMeasure m n s).real
          {ω : SparseJLTOutcome m n s |
            (1 - eps) * ‖x‖ ^ 2 ≤ ‖sparseJLTLinearMap s ω x‖ ^ 2 ∧
              ‖sparseJLTLinearMap s ω x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2} := by
  intro m n s delta eps x
  have hdelta : 0 < delta := by norm_num [delta]
  have heps0 : 0 < eps := by norm_num [eps]
  have hs : 1 ≤ s := by decide
  have hm : 1 ≤ m := by decide
  have hmn : m < n := by decide
  have hx_at0 : x 0 = 1 := by simp [x]
  have hx_at1 : x 1 = 1 := by simp [x]
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [hx_at0] at h0
  have hx_pair : ∃ i j : Fin n, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 :=
    ⟨0, 1, by decide, by simp [hx_at0], by simp [hx_at1]⟩
  have hp : (s : ℝ) / (m : ℝ) ≤ 1 / 30 := by norm_num [s, m]
  have hlog15 : (1 : ℝ) ≤ Real.log 15 := by
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have h3 : Real.exp 1 ≤ 15 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have heps : eps ≤ ((s : ℝ) / (m : ℝ)) * Real.log (1 / (2 * ((s : ℝ) / (m : ℝ)))) := by
    have hsimp : 1 / (2 * ((s : ℝ) / (m : ℝ))) = 15 := by norm_num [s, m]
    have hp_eq : (s : ℝ) / (m : ℝ) = 1 / 30 := by norm_num [s, m]
    rw [hsimp, hp_eq]
    dsimp only [eps]
    linarith
  have hratio : 25 * eps / ((s : ℝ) / (m : ℝ)) = 25 := by norm_num [eps, s, m]
  have hlog26 : (2 : ℝ) ≤ Real.log 26 := by
    have he2 : Real.exp 2 ≤ 9 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have h26 : Real.exp 2 ≤ 26 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 2) h26
  have hh25_ge : (1 / 12 : ℝ) ≤ bennettH 25 := by
    rw [bennettH_def]
    nlinarith
  have hh25_pos : 0 < bennettH 25 := by linarith
  have hinv_le : (bennettH 25)⁻¹ ≤ 12 := by
    rw [inv_le_comm₀ hh25_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  have hlog20 : Real.log (2 / delta) ≤ 3 := by
    have he3 : (20 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2718 / 1000 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr
      linarith [show (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 by norm_num]
    have h20 : 2 / delta ≤ Real.exp 3 := by
      have h20_eq : 2 / delta = 20 := by norm_num [delta]
      linarith
    have hlog := Real.log_le_log (by norm_num [delta] : (0 : ℝ) < 2 / delta) h20
    simpa using hlog
  have hdim :
      (4 * Real.log (2 / delta) / eps ^ 2) *
        (bennettH (25 * eps / ((s : ℝ) / (m : ℝ))))⁻¹ ≤ (m : ℝ) := by
    rw [hratio]
    have h1 : 4 * Real.log (2 / delta) / eps ^ 2 ≤ 4 * 3 / (1 / 30 : ℝ) ^ 2 := by
      have hsub : 4 * Real.log (2 / delta) ≤ 4 * 3 := by linarith
      have heps_sq : eps ^ 2 = (1 / 30 : ℝ) ^ 2 := by norm_num [eps]
      rw [heps_sq]
      exact div_le_div_of_nonneg_right hsub (by positivity)
    have h1_nonneg : 0 ≤ 4 * Real.log (2 / delta) / eps ^ 2 := by
      have : 0 ≤ Real.log (2 / delta) := Real.log_nonneg (by norm_num [delta])
      positivity
    have hprod :
        (4 * Real.log (2 / delta) / eps ^ 2) * (bennettH 25)⁻¹ ≤
          (4 * 3 / (1 / 30 : ℝ) ^ 2) * 12 :=
      mul_le_mul h1 hinv_le (inv_nonneg.mpr hh25_pos.le) (by positivity)
    have hm_eq : (m : ℝ) = 150000 := by norm_num [m]
    linarith
  exact ⟨hdelta, heps0, hs, hm, hmn, hx0, hx_pair, hp, heps, hdim,
    sparseJLT_nearly_isometric hdelta heps0 hs hm hp heps hdim x⟩

end NonVacuity

end Papers.arxiv_2407_14518

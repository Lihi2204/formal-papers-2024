module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heshan Fernando, Han Shen, Parikshit Ram,
   Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen, "Understanding Forgetting in LLM
   Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective",
   arXiv:2410.15483 (v4), https://arxiv.org/abs/2410.15483. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15483.BasicClaims
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lower Bound for Sequential DPO and SFT

Formalizes the 1D two-prompt counterexample, closed-form objective and gradient evaluations,
the numerical `λ = 1 / 2` optimality-gap bound, the reflected-sigmoid comparison lemma, and
the full non-diminishing optimality-gap theorem for Sequential DPO and SFT across arbitrary
trade-off weights `λ ∈ (0, 1)` and arbitrary initializations in `arXiv:2410.15483v4`.

## Main declarations

- **Table 2 setup and closed-form 1D calculus**: `table2Phi`, `table2DpoData`, `table2SftData`,
  `boundedFeatureWith_table2Phi`, `boundedFeature_table2Phi`, `softmaxDpoObj_table2`,
  `softmaxSftObj_table2`, `softmaxDpoGrad_table2`, `softmaxSftGrad_table2`.
- **Explicit `λ = 1 / 2` numerical lower bound**: `optVal_mixObj_table2_half_le`,
  `mixGap_table2_half_ge_of_nonneg`.
- **Reflected-sigmoid comparison lemma and trajectory comparison**: `sigSeqIter`,
  `lemma_sig_sequence`, `eq_first_difference_seqOutput`.
- **Exponential-potential analysis and full lower bound**: `seqPhase1Iter_table2_exp_le`,
  `seqPhase1Iter_table2_ge_neg_two_log`, `seqOutput_table2_ge_of_sum_ge`,
  `thm_seq_lower_bound`, `thm_seq_lower_bound_exists`, `thm_seq_lower_bound_sqrt`,
  `thm_seq_lower_bound_isBigO`, `thm_seq_lower_bound_seq`,
  `seq_summable_stepsize_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2410.15483v4`):
  - Section 3.1–3.2 (Algorithm 1, Assumption 3.2, Theorem 3.3): sequential lower bound for all
    `λ ∈ (0, 1)`.
  - Appendix A.2: Table 2, Equation (21), Lemma A.3, and Equation (25).
-/

public section

open Set Finset BigOperators MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2410_15483

/-! ### 1. Lower-bound feature map, datasets, and 1D closed-form evaluations -/

section Table2Setup

/-- One-dimensional two-prompt, two-output feature map for the sequential lower-bound
construction (`x_1 = 0`, `x_2 = 1`, `y ∈ {0, 1}`). -/
noncomputable def table2Phi (y x : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  if x = 0 then
    if y = 0 then WithLp.toLp 2 ![-1 / 2] else WithLp.toLp 2 ![-1]
  else
    if y = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![1 / 2]

theorem table2Phi_def :
    table2Phi = fun y x : Fin 2 ↦
      if x = 0 then
        if y = 0 then WithLp.toLp 2 ![-1 / 2] else WithLp.toLp 2 ![-1]
      else
        if y = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![1 / 2] := by rfl

@[simp]
theorem table2Phi_apply (y x : Fin 2) :
    table2Phi y x =
      if x = 0 then
        if y = 0 then WithLp.toLp 2 ![-1 / 2] else WithLp.toLp 2 ![-1]
      else
        if y = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![1 / 2] := by rfl

/-- Feature vector for prompt `0` and preferred output `1`. -/
theorem table2Phi_1_0 : table2Phi 1 0 = WithLp.toLp 2 ![-1] := by simp

/-- Feature vector for prompt `0` and rejected output `0`. -/
theorem table2Phi_0_0 : table2Phi 0 0 = WithLp.toLp 2 ![-1 / 2] := by simp

/-- Feature vector for prompt `1` and SFT target output `0`. -/
theorem table2Phi_0_1 : table2Phi 0 1 = WithLp.toLp 2 ![1] := by simp

/-- Feature vector for prompt `1` and SFT non-target output `1`. -/
theorem table2Phi_1_1 : table2Phi 1 1 = WithLp.toLp 2 ![1 / 2] := by simp

/-- Single-sample DPO dataset `{(0, 1, 0)}` for the lower-bound construction. -/
def table2DpoData : Fin 1 → Fin 2 × Fin 2 × Fin 2 := fun _ ↦ (0, 1, 0)

theorem table2DpoData_def :
    table2DpoData = fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2)) := by rfl

@[simp]
theorem table2DpoData_apply (i : Fin 1) : table2DpoData i = (0, 1, 0) := by rfl

/-- Single-sample SFT dataset `{(1, 0)}` for the lower-bound construction. -/
def table2SftData : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (1, 0)

theorem table2SftData_def :
    table2SftData = fun _ : Fin 1 ↦ ((1 : Fin 2), (0 : Fin 2)) := by rfl

@[simp]
theorem table2SftData_apply (i : Fin 1) : table2SftData i = (1, 0) := by rfl

/-- Every feature vector in `table2Phi` has Euclidean norm at most `1`. -/
theorem boundedFeatureWith_table2Phi : BoundedFeatureWith table2Phi 1 := by
  rw [boundedFeatureWith_iff]
  refine ⟨one_pos, fun x y ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  fin_cases x <;> fin_cases y <;> simp <;> norm_num

/-- `table2Phi` satisfies the bounded-feature condition. -/
theorem boundedFeature_table2Phi : BoundedFeature table2Phi := by
  rw [boundedFeature_def]
  exact ⟨1, boundedFeatureWith_table2Phi⟩

private lemma inner_finOne (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Closed-form 1D evaluation of `softmaxDpoObj` on `table2Phi` and `table2DpoData` at `β = 1`. -/
theorem softmaxDpoObj_table2 (θ_ref θ : EuclideanSpace ℝ (Fin 1)) :
    softmaxDpoObj table2Phi θ_ref 1 table2DpoData θ =
      Real.log (1 + Real.exp ((θ 0 - θ_ref 0) / 2)) := by
  rw [softmaxDpoObj_def, dpoObj_eq_avg_dpoSampleLoss]
  simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, table2DpoData_apply, dpoSampleLoss_softmaxPolicy]
  rw [inner_finOne]
  simp only [PiLp.sub_apply, table2Phi_1_0, table2Phi_0_0]
  have hcoord : (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) 0 -
      (WithLp.toLp 2 ![-1 / 2] : EuclideanSpace ℝ (Fin 1)) 0 = -1 / 2 := by
    simp; ring
  rw [hcoord]
  ring_nf

/-- Closed-form 1D evaluation of `softmaxSftObj` on `table2Phi` and `table2SftData`. -/
theorem softmaxSftObj_table2 (θ : EuclideanSpace ℝ (Fin 1)) :
    softmaxSftObj table2Phi table2SftData θ = Real.log (1 + Real.exp (-θ 0 / 2)) := by
  rw [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
  simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, table2SftData_apply, sftSampleLoss_softmaxPolicy]
  rw [Fin.sum_univ_two]
  simp_rw [inner_finOne]
  rw [table2Phi_0_1, table2Phi_1_1]
  simp only [Matrix.cons_val_zero, mul_one]
  have hexp : Real.exp (θ 0) + Real.exp (θ 0 * (1 / 2)) =
      Real.exp (θ 0) * (1 + Real.exp (-θ 0 / 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    congr 1
    ring_nf
  rw [hexp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  ring

/-- Closed-form 1D evaluation of `softmaxDpoGrad` on `table2Phi` at `β = 1`. -/
theorem softmaxDpoGrad_table2 (θ_ref θ : EuclideanSpace ℝ (Fin 1)) :
    (softmaxDpoGrad table2Phi θ_ref 1 0 1 0 θ) 0 =
      (1 / 2) * Real.sigmoid ((θ 0 - θ_ref 0) / 2) := by
  rw [softmaxDpoGrad_eq, one_mul, one_mul, inner_finOne]
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    table2Phi_1_0, table2Phi_0_0]
  have hcoord : (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) 0 -
      (WithLp.toLp 2 ![-1 / 2] : EuclideanSpace ℝ (Fin 1)) 0 = -1 / 2 := by
    simp; ring
  have harg : (θ 0 - θ_ref 0) * (-1 / 2) = -((θ 0 - θ_ref 0) / 2) := by ring
  rw [hcoord, harg, ← Real.sigmoid_neg, neg_neg]
  ring_nf

/-- Closed-form 1D evaluation of `softmaxSftGrad` on `table2Phi`. -/
theorem softmaxSftGrad_table2 (θ : EuclideanSpace ℝ (Fin 1)) :
    (softmaxSftGrad table2Phi 1 0 θ) 0 = -(1 / 2) * Real.sigmoid (-(θ 0 / 2)) := by
  rw [softmaxSftGrad_eq, meanFeature_eq_sum_softmaxPolicy]
  simp only [PiLp.neg_apply, PiLp.sub_apply, Fin.sum_univ_two, table2Phi_0_1, table2Phi_1_1,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have hsum : softmaxPolicy table2Phi θ 1 0 + softmaxPolicy table2Phi θ 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_softmaxPolicy_eq_one table2Phi θ 1
  have hp1 : softmaxPolicy table2Phi θ 1 1 = Real.sigmoid (-(θ 0 / 2)) := by
    rw [softmaxPolicy_eq_div, Real.sigmoid_def, neg_neg, Fin.sum_univ_two]
    simp_rw [inner_finOne]
    rw [table2Phi_0_1, table2Phi_1_1]
    simp only [Matrix.cons_val_zero, mul_one]
    have hexp : Real.exp (θ 0) = Real.exp (θ 0 * (1 / 2)) * Real.exp (θ 0 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos : 0 < Real.exp (θ 0 * (1 / 2)) := Real.exp_pos _
    rw [hexp]
    have hden : Real.exp (θ 0 * (1 / 2)) * Real.exp (θ 0 / 2) + Real.exp (θ 0 * (1 / 2)) =
        Real.exp (θ 0 * (1 / 2)) * (1 + Real.exp (θ 0 / 2)) := by ring
    rw [hden, div_mul_eq_div_div, div_self hpos.ne', one_div]
  linarith [hsum, hp1]

private lemma exp_neg_half_add_five_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    (θ 0 - (WithLp.toLp 2 ![-10] : EuclideanSpace ℝ (Fin 1)) 0) / 2 = θ 0 / 2 + 5 := by
  simp; ring

private lemma one_add_exp_five_halves_sq_le : (1 + Real.exp (2.5 : ℝ)) ^ 2 ≤ 173.78 := by
  have hexp5 : Real.exp (2.5 : ℝ) ^ 2 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp_lt : Real.exp (2.5 : ℝ) ≤ 12.1825 := by
    have hpow : Real.exp (2.5 : ℝ) ^ 2 ≤ (12.1825 : ℝ) ^ 2 := by
      rw [hexp5]
      have h1 : (Real.exp 1) ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5
      exact h1.trans (by norm_num)
    nlinarith [Real.exp_pos (2.5 : ℝ)]
  have h1 : 1 + Real.exp (2.5 : ℝ) ≤ 13.1825 := by linarith
  have h2 : (1 + Real.exp (2.5 : ℝ)) ^ 2 ≤ (13.1825 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  exact h2.trans (by norm_num)

/-- Explicit upper bound on the optimal `λ = 1 / 2` mixture value at `θ_ref = -10`. -/
theorem optVal_mixObj_table2_half_le :
    optVal Set.univ
        (mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) (1 / 2)) ≤
      (1 / 2) * Real.log 173.78 := by
  let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5]
  have hopt_le :
      optVal Set.univ
          (mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
            (softmaxSftObj table2Phi table2SftData) (1 / 2)) ≤
        mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) (1 / 2) θ_star := by
    rw [optVal_def]
    exact csInf_le
      (bddBelow_image_mixObj_softmax Set.univ table2Phi (WithLp.toLp 2 ![-10]) 1
        table2DpoData table2SftData (by norm_num) (by norm_num))
      ⟨θ_star, Set.mem_univ _, rfl⟩
  have hval :
      mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) (1 / 2) θ_star =
        (1 / 2) * Real.log ((1 + Real.exp (2.5 : ℝ)) ^ 2) := by
    rw [mixObj_apply, softmaxDpoObj_table2, softmaxSftObj_table2, exp_neg_half_add_five_eq]
    have hcoord : θ_star 0 = -5 := by simp [θ_star]
    rw [hcoord]
    have h25 : (-5 : ℝ) / 2 + 5 = 2.5 := by norm_num
    have hn25 : -(-5 : ℝ) / 2 = 2.5 := by norm_num
    rw [h25, hn25, Real.log_pow]
    ring
  have hlog : Real.log ((1 + Real.exp (2.5 : ℝ)) ^ 2) ≤ Real.log 173.78 :=
    Real.log_le_log (by positivity) one_add_exp_five_halves_sq_le
  linarith [hopt_le, hval, hlog]

/-- On `θ 0 ≥ 0`, the `λ = 1 / 2` mixture optimality gap at `θ_ref = -10` is at least
`0.256843`. -/
theorem mixGap_table2_half_ge_of_nonneg {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ 0) :
    (0.256843 : ℝ) ≤
      mixGap Set.univ (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) (1 / 2) θ := by
  rw [mixGap_def, mixObj_apply, softmaxDpoObj_table2, softmaxSftObj_table2,
    exp_neg_half_add_five_eq]
  have hprod_ge : 2 * (1 + Real.exp 5) ≤
      (1 + Real.exp (θ 0 / 2 + 5)) * (1 + Real.exp (-θ 0 / 2)) := by
    have hsplit : Real.exp (θ 0 / 2 + 5) = Real.exp 5 * Real.exp (θ 0 / 2) := by
      rw [add_comm, Real.exp_add]
    have hprod_id : Real.exp (θ 0 / 2) * Real.exp (-θ 0 / 2) = 1 := by
      rw [← Real.exp_add, show θ 0 / 2 + -θ 0 / 2 = 0 by ring, Real.exp_zero]
    have he1 : 0 ≤ Real.exp (θ 0 / 2) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ θ 0 / 2 by linarith)]
    have he2 : 0 ≤ Real.exp 5 - Real.exp (-θ 0 / 2) := by
      have hle : Real.exp (-θ 0 / 2) ≤ Real.exp 5 :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmul_nn : 0 ≤ (Real.exp (θ 0 / 2) - 1) * (Real.exp 5 - Real.exp (-θ 0 / 2)) :=
      mul_nonneg he1 he2
    have hdiff :
        (1 + Real.exp (θ 0 / 2 + 5)) * (1 + Real.exp (-θ 0 / 2)) - 2 * (1 + Real.exp 5) =
          (Real.exp (θ 0 / 2) - 1) * (Real.exp 5 - Real.exp (-θ 0 / 2)) := by
      rw [hsplit]
      have hcalc : Real.exp 5 * Real.exp (θ 0 / 2) * Real.exp (-θ 0 / 2) = Real.exp 5 := by
        rw [mul_assoc, hprod_id, mul_one]
      calc
        (1 + Real.exp 5 * Real.exp (θ 0 / 2)) * (1 + Real.exp (-θ 0 / 2)) - 2 * (1 + Real.exp 5)
            = Real.exp 5 * Real.exp (θ 0 / 2) * Real.exp (-θ 0 / 2) - Real.exp 5 +
                (Real.exp 5 * Real.exp (θ 0 / 2) - Real.exp 5 + Real.exp (-θ 0 / 2) - 1) := by
              ring
        _ = (Real.exp (θ 0 / 2) - 1) * (Real.exp 5 - Real.exp (-θ 0 / 2)) := by
              rw [hcalc]
              linear_combination hprod_id
    linarith [hmul_nn, hdiff]
  have hobj_ge : (1 / 2) * Real.log (2 * (1 + Real.exp 5)) ≤
      (1 / 2) * Real.log (1 + Real.exp (θ 0 / 2 + 5)) +
        (1 - 1 / 2) * Real.log (1 + Real.exp (-θ 0 / 2)) := by
    have hmul_log : Real.log (2 * (1 + Real.exp 5)) ≤
        Real.log (1 + Real.exp (θ 0 / 2 + 5)) + Real.log (1 + Real.exp (-θ 0 / 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hprod_ge
    linarith
  have hexp_bound : Real.exp (2 * (0.256843 : ℝ)) ≤ 2 * (1 + Real.exp 5) / 173.78 := by
    have hlhs : Real.exp (2 * (0.256843 : ℝ)) ≤ (17 / 10 : ℝ) := by
      have hpow : Real.exp (13 / 25 : ℝ) ^ 25 ≤ (17 / 10 : ℝ) ^ 25 := by
        have heq : Real.exp (13 / 25 : ℝ) ^ 25 = (Real.exp 1) ^ 13 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          norm_num
        rw [heq]
        have hpow13 : (Real.exp 1) ^ 13 ≤ (2.7182818286 : ℝ) ^ 13 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 13
        exact hpow13.trans (by norm_num)
      have hle_17 : Real.exp (13 / 25 : ℝ) ≤ 17 / 10 := by
        by_contra hlt
        push Not at hlt
        have hp := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 25 ≠ 0)
        linarith
      exact (Real.exp_le_exp.mpr (by norm_num)).trans hle_17
    have hrhs : (17 / 10 : ℝ) ≤ 2 * (1 + Real.exp 5) / 173.78 := by
      have h5 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 5 := by
        have h5_eq : Real.exp 5 = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h5_eq]
        exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
      rw [le_div_iff₀ (by norm_num)]
      linarith [h5, show (2.7182818283 : ℝ) ^ 5 ≥ 148.413 by norm_num]
    exact hlhs.trans hrhs
  have hlog_num : (0.256843 : ℝ) ≤ (1 / 2) * Real.log (2 * (1 + Real.exp 5) / 173.78) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_bound
    rw [Real.log_exp] at hlog
    linarith
  have hdiv : Real.log (2 * (1 + Real.exp 5) / 173.78) =
      Real.log (2 * (1 + Real.exp 5)) - Real.log 173.78 :=
    Real.log_div (by positivity) (by norm_num)
  linarith [optVal_mixObj_table2_half_le]

end Table2Setup

/-! ### 2. Reflected-sigmoid sequence comparison and Phase 1/2 trajectory comparison -/

section ComparisonLemma

/-- One-dimensional reflected-sigmoid iteration `θ_{t+1} = θ_t + α_t / (1 + exp(c θ_t))`
with `1`-based indexing (`θ_0 = θ_1 = θ_init`). -/
noncomputable def sigSeqIter (c : ℝ) (α : ℕ → ℝ) (θ_init : ℝ) : ℕ → ℝ
  | 0 => θ_init
  | 1 => θ_init
  | t + 2 =>
    let prev := sigSeqIter c α θ_init (t + 1)
    prev + α (t + 1) * Real.sigmoid (-(c * prev))

@[simp]
theorem sigSeqIter_zero (c : ℝ) (α : ℕ → ℝ) (θ_init : ℝ) :
    sigSeqIter c α θ_init 0 = θ_init := by rfl

@[simp]
theorem sigSeqIter_one (c : ℝ) (α : ℕ → ℝ) (θ_init : ℝ) :
    sigSeqIter c α θ_init 1 = θ_init := by rfl

theorem sigSeqIter_step (c : ℝ) (α : ℕ → ℝ) (θ_init : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sigSeqIter c α θ_init (t + 1) =
      sigSeqIter c α θ_init t + α t * Real.sigmoid (-(c * sigSeqIter c α θ_init t)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rfl

/-- Telescoping sum representation of `sigSeqIter` from `1` to `T`. -/
theorem sigSeqIter_eq_add_sum (c : ℝ) (α : ℕ → ℝ) (θ_init : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    sigSeqIter c α θ_init T =
      θ_init + ∑ t ∈ Finset.Ico 1 T, α t * Real.sigmoid (-(c * sigSeqIter c α θ_init t)) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sigSeqIter_step c α θ_init hk, Finset.sum_Ico_succ_top hk]
    nth_rw 1 [ih]
    ring

private lemma sigmoid_mul_one_sub_le_quarter (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

/-- Monotonicity and contraction comparison for two trajectories of `sigSeqIter`:
when `0 < c`, `0 ≤ α t`, `c * α t / 4 ≤ 1`, and `0 ≤ θ₁ - θ'₁`, the ordering persists and
satisfies `θ₁_t - θ'₁_t ≥ (θ₁ - θ'₁) * ∏_{i=1}^{t-1} (1 - c α_i / 4)`. -/
theorem lemma_sig_sequence {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ} (hα₀ : ∀ t, 0 ≤ α t)
    (hα₁ : ∀ t, c * α t / 4 ≤ 1) {θ₁ θ'₁ : ℝ} (hinit : 0 ≤ θ₁ - θ'₁)
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ sigSeqIter c α θ₁ t - sigSeqIter c α θ'₁ t ∧
      (θ₁ - θ'₁) * ∏ i ∈ Finset.Ico 1 t, (1 - c * α i / 4) ≤
        sigSeqIter c α θ₁ t - sigSeqIter c α θ'₁ t := by
  induction t, ht using Nat.le_induction with
  | base => simp [hinit]
  | succ k hk ih =>
    rcases ih with ⟨ih_nn, ih_prod⟩
    rw [sigSeqIter_step c α θ₁ hk, sigSeqIter_step c α θ'₁ hk, Finset.prod_Ico_succ_top hk]
    set a := sigSeqIter c α θ₁ k
    set b := sigSeqIter c α θ'₁ k
    have hstep_ge : (1 - c * α k / 4) * (a - b) ≤
        (a + α k * Real.sigmoid (-(c * a))) - (b + α k * Real.sigmoid (-(c * b))) := by
      rcases eq_or_lt_of_le (show b ≤ a by linarith) with hba | hba
      · rw [hba]
        simp
      · let f : ℝ → ℝ := fun x ↦ Real.sigmoid (-(c * x))
        let f' : ℝ → ℝ := fun x ↦ -c * (Real.sigmoid (-c * x) * (1 - Real.sigmoid (-c * x)))
        have hf : ∀ x, HasDerivAt f (f' x) x := fun x ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -(c * u)) (-c) x := by
            have h1 : (fun u : ℝ ↦ -(c * u)) = fun u ↦ -c * u :=
              funext fun u ↦ (neg_mul c u).symm
            rw [h1]
            simpa using (hasDerivAt_id x).const_mul (-c)
          refine ((Real.hasDerivAt_sigmoid (-(c * x))).comp x hlin).congr_deriv ?_
          dsimp [f']
          rw [neg_mul c x]
          ring
        obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f f' hba
          (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
        have hslope : f a - f b = f' ξ * (a - b) := by
          rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')]
        have hq : Real.sigmoid (-c * ξ) * (1 - Real.sigmoid (-c * ξ)) ≤ 1 / 4 :=
          sigmoid_mul_one_sub_le_quarter (-c * ξ)
        have hdiff_ge : -(c * α k / 4) * (a - b) ≤ α k * (f a - f b) := by
          rw [hslope]
          have heq : α k * (f' ξ * (a - b)) =
              -(c * α k * (Real.sigmoid (-c * ξ) * (1 - Real.sigmoid (-c * ξ)))) * (a - b) := by
            dsimp [f']; ring
          rw [heq]
          have hcoef : -(c * α k / 4) ≤
              -(c * α k * (Real.sigmoid (-c * ξ) * (1 - Real.sigmoid (-c * ξ)))) := by
            have hmul :
                c * α k * (Real.sigmoid (-c * ξ) * (1 - Real.sigmoid (-c * ξ))) ≤
                  c * α k / 4 := by
              have hca : 0 ≤ c * α k := mul_nonneg hc.le (hα₀ k)
              nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hba.le)
        have : (a + α k * f a) - (b + α k * f b) = (a - b) + α k * (f a - f b) := by ring
        dsimp [f] at hdiff_ge this
        linarith
    have hnonneg_fac : 0 ≤ 1 - c * α k / 4 := by linarith [hα₁ k]
    refine ⟨(mul_nonneg hnonneg_fac ih_nn).trans hstep_ge, ?_⟩
    calc
      (θ₁ - θ'₁) * ((∏ i ∈ Finset.Ico 1 k, (1 - c * α i / 4)) * (1 - c * α k / 4))
          = (1 - c * α k / 4) * ((θ₁ - θ'₁) * ∏ i ∈ Finset.Ico 1 k, (1 - c * α i / 4)) := by
            ring
      _ ≤ (1 - c * α k / 4) * (a - b) := mul_le_mul_of_nonneg_left ih_prod hnonneg_fac
      _ ≤ (a + α k * Real.sigmoid (-(c * a))) -
            (b + α k * Real.sigmoid (-(c * b))) := hstep_ge

private lemma seqPhase1Iter_table2_step (θ_ref : EuclideanSpace ℝ (Fin 1)) (α : ℕ → ℝ)
    {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 1) (θ_init : EuclideanSpace ℝ (Fin 1))
    (u : Fin (T - 1) → Fin 1) :
    (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T θ_init u
        (t + 1)) 0 =
      (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T θ_init u t) 0 -
        (α t / 2) *
          Real.sigmoid (((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
            table2DpoData α T θ_init u t) 0 - θ_ref 0) / 2) := by
  rw [seqPhase1Iter_step Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α ht₁ ht₂,
    Optimization.projSubgradStep_univ]
  simp only [table2DpoData_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    softmaxDpoGrad_table2]
  ring

private lemma seqPhase2Iter_table2_step (α : ℕ → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 1)
    (θ_dpo : EuclideanSpace ℝ (Fin 1)) (v : Fin (T - 1) → Fin 1) :
    (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v (t + 1)) 0 =
      (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v t) 0 +
        (α t / 2) *
          Real.sigmoid (-((seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T
            θ_dpo v t) 0 / 2)) := by
  rw [seqPhase2Iter_step Set.univ (softmaxSftGrad table2Phi) table2SftData α ht₁ ht₂,
    Optimization.projSubgradStep_univ]
  simp only [table2SftData_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    softmaxSftGrad_table2]
  ring

private lemma seqPhase1Iter_table2_eq_sigSeqIter (θ_ref : EuclideanSpace ℝ (Fin 1)) (α : ℕ → ℝ)
    {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (θ_init : EuclideanSpace ℝ (Fin 1))
    (u : Fin (T - 1) → Fin 1) :
    -((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T θ_init u t) 0 -
        θ_ref 0) =
      sigSeqIter (1 / 2) (fun i ↦ α i / 2) (-(θ_init 0 - θ_ref 0)) t := by
  induction t, ht₁ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' : k ≤ T - 1 := by omega
    rw [seqPhase1Iter_table2_step θ_ref α hk hk' θ_init u, sigSeqIter_step _ _ _ hk,
      ← ih (by omega)]
    have heq2 : ((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T
          θ_init u k) 0 - θ_ref 0) / 2 =
        -((1 / 2) * -((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T
          θ_init u k) 0 - θ_ref 0)) := by ring
    rw [heq2]
    ring

private lemma seqPhase2Iter_table2_eq_sigSeqIter (α : ℕ → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t)
    (ht₂ : t ≤ T) (θ_dpo : EuclideanSpace ℝ (Fin 1)) (v : Fin (T - 1) → Fin 1) :
    (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v t) 0 =
      sigSeqIter (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) t := by
  induction t, ht₁ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' : k ≤ T - 1 := by omega
    rw [seqPhase2Iter_table2_step α hk hk' θ_dpo v, sigSeqIter_step _ _ _ hk, ← ih (by omega)]
    have heq : -((seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v k) 0 /
        2) = -((1 / 2) * (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T
        θ_dpo v k) 0) := by ring
    rw [heq]

/-- Sequential trajectory comparison at `θ_ref = -10`, `β = 1`, `θ_init = 0`: whenever
`1 ≤ T`, `0 ≤ α t`, `α t / 16 ≤ 1`, and the Phase-1 endpoint satisfies `θ^1_T 0 ≤ -10`,
the final iterate satisfies `0 ≤ θ̂_Seq 0` and hence `0.256843 ≤ G_{Mix, 1/2}(θ̂_Seq)`. -/
theorem eq_first_difference_seqOutput {α : ℕ → ℝ} (hα₀ : ∀ t, 0 ≤ α t)
    (hα₁ : ∀ t, α t / 16 ≤ 1) {T : ℕ} (hT : 1 ≤ T) (ω : SeqOutcome 1 1 T T)
    (hphase1 :
      (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
        table2DpoData α T 0 ω.1 T) 0 ≤ -10) :
    0 ≤ (seqOutput Set.univ (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
      (softmaxSftGrad table2Phi) table2DpoData table2SftData α α T T 0 ω) 0 ∧
    (0.256843 : ℝ) ≤ mixGap Set.univ
      (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
      (softmaxSftObj table2Phi table2SftData) (1 / 2)
      (seqOutput Set.univ (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
        (softmaxSftGrad table2Phi) table2DpoData table2SftData α α T T 0 ω) := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  let θ_dpo := seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T 0 ω.1 T
  have href0 : θ_ref 0 = -10 := by simp [θ_ref]
  have hcomp : ∀ t, 1 ≤ t →
      0 ≤ sigSeqIter (1 / 2) (fun i ↦ α i / 2) (-10) t -
        sigSeqIter (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) t := fun t ht ↦
    (lemma_sig_sequence (by norm_num : (0 : ℝ) < 1 / 2)
      (fun i ↦ by linarith [hα₀ i])
      (fun i ↦ by linarith [hα₁ i])
      (by linarith [hphase1]) ht).1
  have hp1_sum : θ_dpo 0 =
      -∑ t ∈ Finset.Ico 1 T, (α t / 2) *
        Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2) (-10) t)) := by
    have hp1 := seqPhase1Iter_table2_eq_sigSeqIter θ_ref α hT le_rfl 0 ω.1
    simp only [PiLp.zero_apply, href0, sub_neg_eq_add, zero_add] at hp1
    rw [sigSeqIter_eq_add_sum (1 / 2) (fun i ↦ α i / 2) (-10) hT] at hp1
    linarith [hp1]
  have hfinal_eq :
      (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
        table2DpoData table2SftData α α T T 0 ω) 0 =
      ∑ t ∈ Finset.Ico 1 T, (α t / 2) *
        (Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) t)) -
          Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2) (-10) t))) := by
    rw [seqOutput_def, seqPhase2Iter_table2_eq_sigSeqIter α hT le_rfl θ_dpo ω.2,
      sigSeqIter_eq_add_sum (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) hT, hp1_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnonneg : 0 ≤ (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
      (softmaxSftGrad table2Phi) table2DpoData table2SftData α α T T 0 ω) 0 := by
    rw [hfinal_eq]
    refine Finset.sum_nonneg fun t ht ↦ mul_nonneg (by linarith [hα₀ t]) ?_
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have hle := hcomp t ht1
    exact sub_nonneg.mpr (Real.sigmoid_le_iff.mpr (by linarith))
  exact ⟨hnonneg, mixGap_table2_half_ge_of_nonneg hnonneg⟩

end ComparisonLemma

/-! ### 3. Exponential-potential analysis and full sequential lower bound for all `λ ∈ (0, 1)` -/

section GeneralLowerBound

private lemma exp_sub_one_le_mul_exp {u U : ℝ} (hu₀ : 0 ≤ u) (huU : u ≤ U) :
    Real.exp u - 1 ≤ Real.exp U * u := by
  rcases eq_or_lt_of_le hu₀ with rfl | hu_pos
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu_pos
      (fun x _ ↦ Real.continuous_exp.continuousWithinAt) (fun x _ ↦ Real.hasDerivAt_exp x)
    have hξU : ξ ≤ U := (Set.mem_Ioo.mp hξ).2.le.trans huU
    have heq : Real.exp u - 1 = Real.exp ξ * u := by
      rw [hslope, Real.exp_zero, sub_zero, div_mul_cancel₀ _ hu_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hξU) hu₀

private lemma sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  rw [Real.sigmoid_def, inv_eq_one_div, div_le_iff₀ (by positivity)]
  have h1 : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos z]

/-- Exponential-potential upper bound after Phase 1: for `1 ≤ T` and `0 ≤ α t ≤ M`,
`exp(-θ^1_T 0 / 2) ≤ exp(-θ_init 0 / 2) + (exp(M / 4 - θ_ref 0 / 2) / 4) * ∑_{t=1}^{T-1} α_t`. -/
theorem seqPhase1Iter_table2_exp_le (θ_ref θ_init : EuclideanSpace ℝ (Fin 1))
    {α : ℕ → ℝ} {M : ℝ} (hα₀ : ∀ t, 0 ≤ α t) (hαM : ∀ t, α t ≤ M)
    {T : ℕ} (hT : 1 ≤ T) (u : Fin (T - 1) → Fin 1) :
    Real.exp (-((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
      table2DpoData α T θ_init u T) 0) / 2) ≤
      Real.exp (-(θ_init 0) / 2) +
        (Real.exp (M / 4 - θ_ref 0 / 2) / 4) * ∑ t ∈ Finset.Ico 1 T, α t := by
  have hbound : ∀ t, 1 ≤ t → t ≤ T →
      Real.exp (-((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
        table2DpoData α T θ_init u t) 0) / 2) ≤
        Real.exp (-(θ_init 0) / 2) +
          (Real.exp (M / 4 - θ_ref 0 / 2) / 4) * ∑ i ∈ Finset.Ico 1 t, α i := by
    intro t ht₁ ht₂
    induction t, ht₁ using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk' : k ≤ T - 1 := by omega
      have ih' := ih (by omega)
      set x := (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
        table2DpoData α T θ_init u k) 0
      set δ := (α k / 4) * Real.sigmoid ((x - θ_ref 0) / 2)
      have hx_next : -((seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
          table2DpoData α T θ_init u (k + 1)) 0) / 2 = -x / 2 + δ := by
        rw [seqPhase1Iter_table2_step θ_ref α hk hk' θ_init u]
        dsimp [x, δ]
        ring
      have hδ₀ : 0 ≤ δ := mul_nonneg (by linarith [hα₀ k]) (Real.sigmoid_nonneg _)
      have hδM : δ ≤ M / 4 := by
        have hs : Real.sigmoid ((x - θ_ref 0) / 2) ≤ 1 := Real.sigmoid_le_one _
        calc
          (α k / 4) * Real.sigmoid ((x - θ_ref 0) / 2) ≤ (α k / 4) * 1 :=
            mul_le_mul_of_nonneg_left hs (by linarith [hα₀ k])
          _ ≤ M / 4 := by linarith [hαM k]
      have hstep_diff :
          Real.exp (-x / 2 + δ) - Real.exp (-x / 2) ≤
            (Real.exp (M / 4 - θ_ref 0 / 2) / 4) * α k := by
        rw [Real.exp_add]
        have h1 : Real.exp (-x / 2) * Real.exp δ - Real.exp (-x / 2) =
            Real.exp (-x / 2) * (Real.exp δ - 1) := by ring
        rw [h1]
        have h2 : Real.exp δ - 1 ≤ Real.exp (M / 4) * δ := exp_sub_one_le_mul_exp hδ₀ hδM
        have h3 : Real.sigmoid ((x - θ_ref 0) / 2) ≤ Real.exp ((x - θ_ref 0) / 2) :=
          sigmoid_le_exp ((x - θ_ref 0) / 2)
        have h4 : δ ≤ (α k / 4) * Real.exp ((x - θ_ref 0) / 2) :=
          mul_le_mul_of_nonneg_left h3 (by linarith [hα₀ k])
        have h5 : Real.exp (-x / 2) * (Real.exp δ - 1) ≤
            Real.exp (-x / 2) * (Real.exp (M / 4) *
              ((α k / 4) * Real.exp ((x - θ_ref 0) / 2))) :=
          mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) (Real.exp_pos _).le
        have he : Real.exp (-x / 2) * Real.exp (M / 4) * Real.exp ((x - θ_ref 0) / 2) =
            Real.exp (M / 4 - θ_ref 0 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp (-x / 2) * (Real.exp δ - 1)
              ≤ Real.exp (-x / 2) * (Real.exp (M / 4) *
                  ((α k / 4) * Real.exp ((x - θ_ref 0) / 2))) := h5
          _ = (Real.exp (-x / 2) * Real.exp (M / 4) * Real.exp ((x - θ_ref 0) / 2)) *
                (α k / 4) := by ring
          _ = (Real.exp (M / 4 - θ_ref 0 / 2) / 4) * α k := by rw [he]; ring
      rw [hx_next, Finset.sum_Ico_succ_top hk]
      linarith
  exact hbound T hT le_rfl

/-- Logarithmic lower bound on the Phase-1 endpoint: for `1 ≤ T` and `0 ≤ α t ≤ M`,
`-2 * log(exp(-θ_init 0 / 2) + (exp(M / 4 - θ_ref 0 / 2) / 4) * ∑ α_t) ≤ θ^1_T 0`. -/
theorem seqPhase1Iter_table2_ge_neg_two_log (θ_ref θ_init : EuclideanSpace ℝ (Fin 1))
    {α : ℕ → ℝ} {M : ℝ} (hα₀ : ∀ t, 0 ≤ α t) (hαM : ∀ t, α t ≤ M)
    {T : ℕ} (hT : 1 ≤ T) (u : Fin (T - 1) → Fin 1) :
    -2 * Real.log (Real.exp (-(θ_init 0) / 2) +
      (Real.exp (M / 4 - θ_ref 0 / 2) / 4) * ∑ t ∈ Finset.Ico 1 T, α t) ≤
      (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
        table2DpoData α T θ_init u T) 0 := by
  have hlog := Real.log_le_log (Real.exp_pos _)
    (seqPhase1Iter_table2_exp_le θ_ref θ_init hα₀ hαM hT u)
  rw [Real.log_exp] at hlog
  linarith

private lemma seqPhase2Iter_table2_mono {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) (T : ℕ)
    (θ_dpo : EuclideanSpace ℝ (Fin 1)) (v : Fin (T - 1) → Fin 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v a) 0 ≤
      (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v b) 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk' : k ≤ T - 1 := by omega
    have ih' := ih (by omega)
    rw [seqPhase2Iter_table2_step α (ha.trans hk) hk' θ_dpo v]
    have hstep : 0 ≤ (α k / 2) * Real.sigmoid (-((seqPhase2Iter Set.univ (softmaxSftGrad table2Phi)
        table2SftData α T θ_dpo v k) 0 / 2)) :=
      mul_nonneg (by linarith [hα k]) (Real.sigmoid_nonneg _)
    linarith

private lemma seqOutput_table2_drift_bound (θ_ref θ_init : EuclideanSpace ℝ (Fin 1))
    {α₁ α₂ : ℕ → ℝ} (hα₂ : ∀ t, 0 ≤ α₂ t) (T₁ : ℕ) {T₂ : ℕ} (hT₂ : 1 ≤ T₂)
    (ω : SeqOutcome 1 1 T₁ T₂) {B : ℝ}
    (hB : (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
      table2DpoData table2SftData α₁ α₂ T₁ T₂ θ_init ω) 0 ≤ B) :
    (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1)
      table2DpoData α₁ T₁ θ_init ω.1 T₁) 0 +
      (∑ t ∈ Finset.Ico 1 T₂, α₂ t) / (2 * (1 + Real.exp (B / 2))) ≤ B := by
  let θ_dpo := seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α₁ T₁
    θ_init ω.1 T₁
  have hy_sum :
      (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α₂ T₂ θ_dpo ω.2 T₂) 0 =
        θ_dpo 0 + ∑ t ∈ Finset.Ico 1 T₂, (α₂ t / 2) *
          Real.sigmoid (-((1 / 2) * (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi)
            table2SftData α₂ T₂ θ_dpo ω.2 t) 0)) := by
    rw [seqPhase2Iter_table2_eq_sigSeqIter α₂ hT₂ le_rfl θ_dpo ω.2,
      sigSeqIter_eq_add_sum (1 / 2) (fun i ↦ α₂ i / 2) (θ_dpo 0) hT₂]
    refine congrArg (θ_dpo 0 + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    have ht₁ : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have ht₂ : t ≤ T₂ := (Finset.mem_Ico.mp ht).2.le
    rw [seqPhase2Iter_table2_eq_sigSeqIter α₂ ht₁ ht₂ θ_dpo ω.2]
  have hdrift :
      (∑ t ∈ Finset.Ico 1 T₂, α₂ t) / (2 * (1 + Real.exp (B / 2))) ≤
        ∑ t ∈ Finset.Ico 1 T₂, (α₂ t / 2) *
          Real.sigmoid (-((1 / 2) * (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi)
            table2SftData α₂ T₂ θ_dpo ω.2 t) 0)) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht₁ : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have ht₂ : t ≤ T₂ := (Finset.mem_Ico.mp ht).2.le
    have hyt_le_B : (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α₂ T₂
        θ_dpo ω.2 t) 0 ≤ B :=
      (seqPhase2Iter_table2_mono hα₂ T₂ θ_dpo ω.2 ht₁ ht₂ le_rfl).trans
        (by simpa [seqOutput_def, θ_dpo] using hB)
    have hsig_ge : 1 / (1 + Real.exp (B / 2)) ≤
        Real.sigmoid (-((1 / 2) * (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi)
          table2SftData α₂ T₂ θ_dpo ω.2 t) 0)) := by
      rw [one_div, ← neg_neg (B / 2), ← Real.sigmoid_def]
      exact Real.sigmoid_le_iff.mpr (by linarith)
    have hmul_eq : α₂ t * (2 * (1 + Real.exp (B / 2)))⁻¹ =
        (α₂ t / 2) * (1 / (1 + Real.exp (B / 2))) := by
      have hne : 1 + Real.exp (B / 2) ≠ 0 := by positivity
      field_simp [hne]
    calc
      α₂ t * (2 * (1 + Real.exp (B / 2)))⁻¹
          = (α₂ t / 2) * (1 / (1 + Real.exp (B / 2))) := hmul_eq
      _ ≤ (α₂ t / 2) * Real.sigmoid (-((1 / 2) * (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi)
            table2SftData α₂ T₂ θ_dpo ω.2 t) 0)) :=
          mul_le_mul_of_nonneg_left hsig_ge (by linarith [hα₂ t])
  have hyT : (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α₂ T₂
      θ_dpo ω.2 T₂) 0 ≤ B := by
    simpa [seqOutput_def, θ_dpo] using hB
  linarith [hy_sum, hdrift, hyT]

/-- Divergence mechanism: for any target level `B : ℝ`, initial parameter `θ_init`, and step-size
cap `M`, there is a threshold `S₀` such that whenever `0 ≤ α t ≤ M` and `S₀ ≤ ∑_{t=1}^{T-1} α_t`,
every trajectory satisfies `B ≤ θ̂_Seq 0`. -/
theorem seqOutput_table2_ge_of_sum_ge (θ_ref θ_init : EuclideanSpace ℝ (Fin 1)) (M B : ℝ) :
    ∃ S₀ : ℝ, ∀ {α : ℕ → ℝ}, (∀ t, 0 ≤ α t) → (∀ t, α t ≤ M) →
      ∀ (T : ℕ), S₀ ≤ ∑ t ∈ Finset.Ico 1 T, α t →
      ∀ ω : SeqOutcome 1 1 T T,
        B ≤ (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
          table2DpoData table2SftData α α T T θ_init ω) 0 := by
  let A : ℝ := Real.exp (-(θ_init 0) / 2)
  let C : ℝ := Real.exp (M / 4 - θ_ref 0 / 2) / 4
  let k : ℝ := 1 / (2 * (1 + Real.exp (B / 2)))
  have hA : 0 < A := Real.exp_pos _
  have hC : 0 < C := by positivity
  have hk : 0 < k := by positivity
  let r : ℝ := k / (4 * C)
  have hr : 0 < r := by positivity
  let S₀ : ℝ := max 1 ((2 / k) * (B + 2 * r * A - 2 - 2 * Real.log r + 1))
  refine ⟨S₀, fun {α} hα₀ hαM T hS ω ↦ ?_⟩
  have hT : 1 ≤ T := by
    by_contra hT0
    have hT_eq : T = 0 := by omega
    subst hT_eq
    have hS0 : (∑ t ∈ Finset.Ico 1 0, α t) = 0 := by simp
    have h1 : (1 : ℝ) ≤ 0 := (le_max_left _ _).trans (hS.trans hS0.le)
    linarith
  by_contra hlt
  push Not at hlt
  have hS_nn : 0 ≤ ∑ t ∈ Finset.Ico 1 T, α t :=
    Finset.sum_nonneg fun t _ ↦ hα₀ t
  set S := ∑ t ∈ Finset.Ico 1 T, α t
  have h1 := seqPhase1Iter_table2_ge_neg_two_log θ_ref θ_init hα₀ hαM hT ω.1
  have h2 := seqOutput_table2_drift_bound θ_ref θ_init hα₀ T hT ω hlt.le
  have hcomb : k * S - 2 * Real.log (A + C * S) ≤ B := by
    have hkS : S / (2 * (1 + Real.exp (B / 2))) = k * S := by dsimp [k]; ring
    linarith [h1, h2, hkS]
  have hlog_bound : Real.log (A + C * S) ≤ r * A + (k / 4) * S - 1 - Real.log r := by
    have hpos : 0 < r * (A + C * S) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_mul hr.ne' (by positivity)] at hlog
    have hrc : r * C = k / 4 := by dsimp [r]; field_simp [hC.ne']
    nlinarith [hlog, hrc]
  have hS_ge : (2 / k) * (B + 2 * r * A - 2 - 2 * Real.log r + 1) ≤ S :=
    (le_max_right _ _).trans hS
  have hkS_ge : B + 2 * r * A - 2 - 2 * Real.log r + 1 ≤ (k / 2) * S := by
    have hmul := mul_le_mul_of_nonneg_left hS_ge (by positivity : 0 ≤ k / 2)
    have hsimp : (k / 2) * ((2 / k) * (B + 2 * r * A - 2 - 2 * Real.log r + 1)) =
        B + 2 * r * A - 2 - 2 * Real.log r + 1 := by
      field_simp [hk.ne']
    linarith
  linarith [hcomb, hlog_bound, hkS_ge]

/-- **Suboptimality lower bound for Sequential DPO and SFT**: on the bounded-feature 1D
two-prompt instance (`BoundedFeature table2Phi`) with `θ_ref = -10` and `β = 1`, for every
bounded step-size schedule `α` whose cumulative sum diverges (`∑_{t=1}^{T-1} α_{T,t} → ∞`), every
initialization `θ_init`, and every trade-off weight `λ ∈ (0, 1)`, there exist `c > 0` and `T₀`
such that the expected `mixGap` is at least `c` for all `T ≥ T₀`. -/
theorem thm_seq_lower_bound {α : ℕ → ℕ → ℝ} (hα₀ : ∀ T t, 0 ≤ α T t)
    (hαM : ∃ M > 0, ∀ T t, α T t ≤ M)
    (hα_sum : Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.Ico 1 T, α T t) Filter.atTop Filter.atTop)
    (θ_init : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c ≤ ∫ ω, mixGap Set.univ
        (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam
        (seqOutput Set.univ
          (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
          (softmaxSftGrad table2Phi) table2DpoData table2SftData
          (α T) (α T) T T θ_init ω)
        ∂(seqMeasure 1 1 T T) := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  let f₁ := softmaxDpoObj table2Phi θ_ref 1 table2DpoData
  let f₂ := softmaxSftObj table2Phi table2SftData
  let F := mixObj f₁ f₂ lam
  have hopt_le : optVal Set.univ F ≤ F 0 := by
    rw [optVal_def]
    exact csInf_le
      (bddBelow_image_mixObj_softmax Set.univ table2Phi θ_ref 1 table2DpoData table2SftData
        hlam.1.le hlam.2.le)
      ⟨0, Set.mem_univ _, rfl⟩
  let B : ℝ := 2 * ((1 + F 0) / lam - 5)
  obtain ⟨M, _, hM⟩ := hαM
  obtain ⟨S₀, hS₀⟩ := seqOutput_table2_ge_of_sum_ge θ_ref θ_init M B
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hα_sum.eventually_ge_atTop S₀)
  refine ⟨1, one_pos, T₀, fun T hT ↦ ?_⟩
  have hpt : ∀ ω : SeqOutcome 1 1 T T,
      (1 : ℝ) ≤ mixGap Set.univ f₁ f₂ lam
        (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
          table2DpoData table2SftData (α T) (α T) T T θ_init ω) := by
    intro ω
    set θ := seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
      table2DpoData table2SftData (α T) (α T) T T θ_init ω
    have hθ_ge : B ≤ θ 0 := hS₀ (hα₀ T) (hM T) T (hT₀ T hT) ω
    have hf₁_ge : θ 0 / 2 + 5 ≤ f₁ θ := by
      dsimp [f₁]
      rw [softmaxDpoObj_table2, exp_neg_half_add_five_eq]
      have hle : Real.exp (θ 0 / 2 + 5) ≤ 1 + Real.exp (θ 0 / 2 + 5) := by linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at hlog
    have hf₂_nn : 0 ≤ f₂ θ := softmaxSftObj_nonneg table2Phi table2SftData θ
    have hF_ge : lam * (θ 0 / 2 + 5) ≤ F θ := by
      dsimp [F]
      rw [mixObj_apply]
      have h1 : lam * (θ 0 / 2 + 5) ≤ lam * f₁ θ := mul_le_mul_of_nonneg_left hf₁_ge hlam.1.le
      have h2 : 0 ≤ (1 - lam) * f₂ θ := mul_nonneg (by linarith [hlam.2]) hf₂_nn
      linarith
    have hlam_B : 1 + F 0 ≤ lam * (θ 0 / 2 + 5) := by
      have hdiv : θ 0 / 2 + 5 ≥ (1 + F 0) / lam := by linarith [hθ_ge]
      calc
        1 + F 0 = lam * ((1 + F 0) / lam) := by field_simp [hlam.1.ne']
        _ ≤ lam * (θ 0 / 2 + 5) := mul_le_mul_of_nonneg_left hdiv hlam.1.le
    rw [mixGap_def]
    linarith [hopt_le, hF_ge, hlam_B]
  have hint :
      ∫ _ : SeqOutcome 1 1 T T, (1 : ℝ) ∂(seqMeasure 1 1 T T) ≤
        ∫ ω, mixGap Set.univ f₁ f₂ lam
          (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
            table2DpoData table2SftData (α T) (α T) T T θ_init ω)
          ∂(seqMeasure 1 1 T T) :=
    integral_mono (integrable_const (1 : ℝ)) .of_finite hpt
  simpa using hint

/-- Existential formulation of the sequential lower bound under bounded features: there exist
bounded features `φ` (`BoundedFeature φ`), reference parameter `θ_ref`, regularization `β > 0`,
and datasets `D_DPO`, `D_SFT` yielding a constant expected optimality gap for every `λ ∈ (0, 1)`. -/
theorem thm_seq_lower_bound_exists :
    ∃ (φ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (_ : BoundedFeature φ) (θ_ref : EuclideanSpace ℝ (Fin 1)) (β : ℝ) (_ : 0 < β)
      (D_DPO : Fin 1 → Fin 2 × Fin 2 × Fin 2) (D_SFT : Fin 1 → Fin 2 × Fin 2),
      ∀ {α : ℕ → ℕ → ℝ}, (∀ T t, 0 ≤ α T t) → (∃ M > 0, ∀ T t, α T t ≤ M) →
        Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.Ico 1 T, α T t) Filter.atTop Filter.atTop →
        ∀ (θ_init : EuclideanSpace ℝ (Fin 1)) {lam : ℝ}, lam ∈ Ioo (0 : ℝ) 1 →
        ∃ c > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
          c ≤ ∫ ω, mixGap Set.univ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
            (seqOutput Set.univ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
              D_DPO D_SFT (α T) (α T) T T θ_init ω)
            ∂(seqMeasure 1 1 T T) :=
  ⟨table2Phi, boundedFeature_table2Phi, WithLp.toLp 2 ![-10], 1, one_pos,
    table2DpoData, table2SftData,
    fun hα₀ hαM hα_sum θ_init _ hlam ↦ thm_seq_lower_bound hα₀ hαM hα_sum θ_init hlam⟩

/-- Corollary of the sequential lower bound for the `α_{T, t} = α₀ / √T` step-size schedule. -/
theorem thm_seq_lower_bound_sqrt {α₀ : ℝ} (hα₀ : 0 < α₀)
    (θ_init : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c ≤ ∫ ω, mixGap Set.univ
        (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam
        (seqOutput Set.univ
          (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
          (softmaxSftGrad table2Phi) table2DpoData table2SftData
          (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T T θ_init ω)
        ∂(seqMeasure 1 1 T T) := by
  let α : ℕ → ℕ → ℝ := fun T _ ↦ α₀ / Real.sqrt (T : ℝ)
  have hnn : ∀ T t, 0 ≤ α T t := fun T _ ↦ by positivity
  have hM : ∃ M > 0, ∀ T t, α T t ≤ M := by
    refine ⟨α₀, hα₀, fun T _ ↦ ?_⟩
    dsimp [α]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [hα₀.le]
    · have h1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hT)
      exact div_le_self hα₀.le h1
  have hsum : Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.Ico 1 T, α T t)
      Filter.atTop Filter.atTop := by
    have hsqrt : Filter.Tendsto (fun T : ℕ ↦ (α₀ / 2) * Real.sqrt (T : ℝ))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsqrt
    filter_upwards [Filter.eventually_ge_atTop 2] with T hT
    dsimp [α]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hT_pos : (0 : ℝ) < Real.sqrt (T : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < T))
    have hhalf : (T : ℝ) / 2 ≤ ((T - 1 : ℕ) : ℝ) := by
      have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ α₀ / Real.sqrt (T : ℝ))
    have heq : ((T : ℝ) / 2) * (α₀ / Real.sqrt (T : ℝ)) = (α₀ / 2) * Real.sqrt (T : ℝ) := by
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      field_simp [hT_pos.ne']
      linarith [hsq]
    linarith [hmul, heq]
  exact thm_seq_lower_bound hnn hM hsum θ_init hlam

private lemma abs_log_one_add_exp_sub_le (u v : ℝ) :
    |Real.log (1 + Real.exp u) - Real.log (1 + Real.exp v)| ≤ |u - v| := by
  have hmono : ∀ a b : ℝ, a ≤ b →
      Real.log (1 + Real.exp b) - Real.log (1 + Real.exp a) ≤ b - a := by
    intro a b hab
    have h1 : 1 + Real.exp b ≤ Real.exp (b - a) * (1 + Real.exp a) := by
      have hexp : Real.exp (b - a) * Real.exp a = Real.exp b := by
        rw [← Real.exp_add, sub_add_cancel]
      have hge1 : 1 ≤ Real.exp (b - a) := Real.one_le_exp (sub_nonneg.mpr hab)
      linarith [hexp, hge1]
    have hlog := Real.log_le_log (by positivity : 0 < 1 + Real.exp b) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    linarith
  rcases le_total u v with huv | hvu
  · have hpos : 0 ≤ Real.log (1 + Real.exp v) - Real.log (1 + Real.exp u) :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr huv]))
    rw [abs_sub_comm (Real.log _), abs_of_nonneg hpos, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hmono u v huv
  · have hpos : 0 ≤ Real.log (1 + Real.exp u) - Real.log (1 + Real.exp v) :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr hvu]))
    rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hmono v u hvu

private lemma exists_isMinOn_mixObj_table2 {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ θ_star : EuclideanSpace ℝ (Fin 1),
      IsMinOn (mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam) Set.univ θ_star := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  let f₁ := softmaxDpoObj table2Phi θ_ref 1 table2DpoData
  let f₂ := softmaxSftObj table2Phi table2SftData
  let F := mixObj f₁ f₂ lam
  let R : ℝ := max 1 (max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam)))) + 1
  have hR : 0 < R := by
    have : (1 : ℝ) ≤ max 1 (max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam)))) := le_max_left _ _
    linarith
  have hcont : Continuous F := by
    have heq : F = fun θ ↦ lam * Real.log (1 + Real.exp (θ 0 / 2 + 5)) +
        (1 - lam) * Real.log (1 + Real.exp (-θ 0 / 2)) := by
      funext θ
      dsimp [F, f₁, f₂]
      rw [mixObj_apply, softmaxDpoObj_table2, softmaxSftObj_table2, exp_neg_half_add_five_eq]
    rw [heq]
    have hcoord : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hlog1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        Real.log (1 + Real.exp (θ 0 / 2 + 5))) :=
      Continuous.log
        (continuous_const.add
          (Real.continuous_exp.comp ((hcoord.div_const 2).add continuous_const)))
        (fun θ ↦ (by positivity : (1 + Real.exp (θ 0 / 2 + 5)) ≠ 0))
    have hlog2 : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        Real.log (1 + Real.exp (-θ 0 / 2))) :=
      Continuous.log
        (continuous_const.add (Real.continuous_exp.comp (hcoord.neg.div_const 2)))
        (fun θ ↦ (by positivity : (1 + Real.exp (-θ 0 / 2)) ≠ 0))
    exact (continuous_const.mul hlog1).add (continuous_const.mul hlog2)
  obtain ⟨θ_star, hθ_mem, hθ_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR.le⟩ hcont.continuousOn
  refine ⟨θ_star, fun θ _ ↦ ?_⟩
  by_cases hball : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
  · exact hθ_min hball
  · have hnorm_gt : R < ‖θ‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hcoord_sq : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    have hcoord_abs : R < |θ 0| := by
      rw [← sq_lt_sq₀ hR.le (abs_nonneg (θ 0)), sq_abs, ← hcoord_sq]
      exact pow_lt_pow_left₀ hnorm_gt hR.le (by norm_num)
    have hF_star_le : F θ_star ≤ F 0 := hθ_min (Metric.mem_closedBall_self hR.le)
    have hf₁_nn : 0 ≤ f₁ θ := softmaxDpoObj_nonneg table2Phi θ_ref 1 table2DpoData θ
    have hf₂_nn : 0 ≤ f₂ θ := softmaxSftObj_nonneg table2Phi table2SftData θ
    have hF0 : F 0 = lam * f₁ 0 + (1 - lam) * f₂ 0 := mixObj_apply f₁ f₂ lam 0
    have hF_gt : F 0 < F θ := by
      rcases lt_abs.mp hcoord_abs with hpos | hneg
      · have hR1 : 2 * (F 0 / lam - 5) < θ 0 := by
          have h1 : 2 * (F 0 / lam - 5) ≤ max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam))) :=
            le_max_left _ _
          have h2 : max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam))) ≤
              max 1 (max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam)))) :=
            le_max_right _ _
          dsimp [R] at hpos
          linarith
        have hlam_gt : F 0 < lam * (θ 0 / 2 + 5) := by
          have hdiv : F 0 / lam < θ 0 / 2 + 5 := by linarith
          calc
            F 0 = lam * (F 0 / lam) := by field_simp [hlam.1.ne']
            _ < lam * (θ 0 / 2 + 5) := mul_lt_mul_of_pos_left hdiv hlam.1
        have hf₁_ge : θ 0 / 2 + 5 ≤ f₁ θ := by
          dsimp [f₁]
          rw [softmaxDpoObj_table2, exp_neg_half_add_five_eq]
          have hlog := Real.log_le_log (Real.exp_pos _)
            (show Real.exp (θ 0 / 2 + 5) ≤ 1 + Real.exp (θ 0 / 2 + 5) by linarith)
          rwa [Real.log_exp] at hlog
        have h1 : lam * (θ 0 / 2 + 5) ≤ lam * f₁ θ :=
          mul_le_mul_of_nonneg_left hf₁_ge hlam.1.le
        have h2 : 0 ≤ (1 - lam) * f₂ θ := mul_nonneg (by linarith [hlam.2]) hf₂_nn
        have hFθ : F θ = lam * f₁ θ + (1 - lam) * f₂ θ := mixObj_apply f₁ f₂ lam θ
        linarith [h1, h2, hlam_gt, hFθ]
      · have hR2 : 2 * (F 0 / (1 - lam)) < -θ 0 := by
          have h1 : 2 * (F 0 / (1 - lam)) ≤ max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam))) :=
            le_max_right _ _
          have h2 : max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam))) ≤
              max 1 (max (2 * (F 0 / lam - 5)) (2 * (F 0 / (1 - lam)))) :=
            le_max_right _ _
          dsimp [R] at hneg
          linarith
        have h1lam : 0 < 1 - lam := by linarith [hlam.2]
        have hlam_gt : F 0 < (1 - lam) * (-θ 0 / 2) := by
          have hdiv : F 0 / (1 - lam) < -θ 0 / 2 := by linarith
          calc
            F 0 = (1 - lam) * (F 0 / (1 - lam)) := by field_simp [h1lam.ne']
            _ < (1 - lam) * (-θ 0 / 2) := mul_lt_mul_of_pos_left hdiv h1lam
        have hf₂_ge : -θ 0 / 2 ≤ f₂ θ := by
          dsimp [f₂]
          rw [softmaxSftObj_table2]
          have hlog := Real.log_le_log (Real.exp_pos _)
            (show Real.exp (-θ 0 / 2) ≤ 1 + Real.exp (-θ 0 / 2) by linarith)
          rwa [Real.log_exp] at hlog
        have h1 : 0 ≤ lam * f₁ θ := mul_nonneg hlam.1.le hf₁_nn
        have h2 : (1 - lam) * (-θ 0 / 2) ≤ (1 - lam) * f₂ θ :=
          mul_le_mul_of_nonneg_left hf₂_ge h1lam.le
        have hFθ : F θ = lam * f₁ θ + (1 - lam) * f₂ θ := mixObj_apply f₁ f₂ lam θ
        linarith [h1, h2, hlam_gt, hFθ]
    exact hF_star_le.trans hF_gt.le

private lemma seqPhase1Iter_table2_drift_le (θ_ref : EuclideanSpace ℝ (Fin 1)) {α : ℕ → ℝ}
    (hα : ∀ t, 0 ≤ α t) {T : ℕ} (hT : 1 ≤ T) (θ_init : EuclideanSpace ℝ (Fin 1))
    (u : Fin (T - 1) → Fin 1) :
    |(seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T θ_init u T) 0 -
        θ_init 0| ≤
      (1 / 2) * ∑ t ∈ Finset.Ico 1 T, α t := by
  have hsum :
      (seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T θ_init u T) 0 -
          θ_init 0 =
        -∑ t ∈ Finset.Ico 1 T, (α t / 2) *
          Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2)
            (-(θ_init 0 - θ_ref 0)) t)) := by
    have hp1 := seqPhase1Iter_table2_eq_sigSeqIter θ_ref α hT le_rfl θ_init u
    rw [sigSeqIter_eq_add_sum (1 / 2) (fun i ↦ α i / 2) (-(θ_init 0 - θ_ref 0)) hT] at hp1
    linarith [hp1]
  rw [hsum, abs_neg]
  have hnonneg : ∀ t ∈ Finset.Ico 1 T,
      0 ≤ (α t / 2) * Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2)
        (-(θ_init 0 - θ_ref 0)) t)) := fun t _ ↦
    mul_nonneg (by linarith [hα t]) (Real.sigmoid_nonneg _)
  rw [abs_of_nonneg (Finset.sum_nonneg hnonneg), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h1 := Real.sigmoid_le_one (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2)
    (-(θ_init 0 - θ_ref 0)) t))
  nlinarith [hα t, h1]

private lemma seqPhase2Iter_table2_drift_le {α : ℕ → ℝ} (hα : ∀ t, 0 ≤ α t) {T : ℕ} (hT : 1 ≤ T)
    (θ_dpo : EuclideanSpace ℝ (Fin 1)) (v : Fin (T - 1) → Fin 1) :
    |(seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v T) 0 -
        θ_dpo 0| ≤
      (1 / 2) * ∑ t ∈ Finset.Ico 1 T, α t := by
  have hsum :
      (seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T θ_dpo v T) 0 -
          θ_dpo 0 =
        ∑ t ∈ Finset.Ico 1 T, (α t / 2) *
          Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) t)) := by
    rw [seqPhase2Iter_table2_eq_sigSeqIter α hT le_rfl θ_dpo v,
      sigSeqIter_eq_add_sum (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) hT]
    ring
  rw [hsum]
  have hnonneg : ∀ t ∈ Finset.Ico 1 T,
      0 ≤ (α t / 2) * Real.sigmoid (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2)
        (θ_dpo 0) t)) := fun t _ ↦
    mul_nonneg (by linarith [hα t]) (Real.sigmoid_nonneg _)
  rw [abs_of_nonneg (Finset.sum_nonneg hnonneg), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h1 := Real.sigmoid_le_one (-((1 / 2) * sigSeqIter (1 / 2) (fun i ↦ α i / 2) (θ_dpo 0) t))
  nlinarith [hα t, h1]

private lemma sum_Ico_one_half_pow_eq {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, (1 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ (T - 1) = 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hpow : (1 / 2 : ℝ) ^ (k - 1) = (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      nth_rw 2 [hk_eq]
      nth_rw 3 [hk_eq]
      rw [pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    linarith [ih, hpow]

/-- Non-vacuity / necessity counterexample for non-summable step sizes: when `α_t = ε (1 / 2)^t`
(summable) and `θ_init` minimizes `f_{Mix, λ}`, the expected optimality gap stays strictly below
`δ` for every horizon `T ≥ 1`. -/
theorem seq_summable_stepsize_counterexample {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ_init : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      0 < ε ∧
      IsMinOn (mixObj (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam) Set.univ θ_init ∧
      Summable (fun t : ℕ ↦ ε * (1 / 2 : ℝ) ^ t) ∧
      ∀ T ≥ 1,
        ∫ ω, mixGap Set.univ
          (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) lam
          (seqOutput Set.univ
            (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
            (softmaxSftGrad table2Phi) table2DpoData table2SftData
            (fun t ↦ ε * (1 / 2 : ℝ) ^ t) (fun t ↦ ε * (1 / 2 : ℝ) ^ t) T T θ_init ω)
          ∂(seqMeasure 1 1 T T) < δ := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  let f₁ := softmaxDpoObj table2Phi θ_ref 1 table2DpoData
  let f₂ := softmaxSftObj table2Phi table2SftData
  let F := mixObj f₁ f₂ lam
  obtain ⟨θ_init, hmin⟩ := exists_isMinOn_mixObj_table2 hlam
  refine ⟨θ_init, δ, hδ, hmin, ?_, fun T hT ↦ ?_⟩
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left δ
  · let α : ℕ → ℝ := fun t ↦ δ * (1 / 2 : ℝ) ^ t
    have hα : ∀ t, 0 ≤ α t := fun t ↦ by positivity
    have hsum_le : ∑ t ∈ Finset.Ico 1 T, α t ≤ δ := by
      have hIco : ∑ t ∈ Finset.Ico 1 T, (1 / 2 : ℝ) ^ t ≤ 1 := by
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (T - 1) := by positivity
        linarith [sum_Ico_one_half_pow_eq hT, hpos]
      dsimp [α]
      rw [← Finset.mul_sum]
      nlinarith [hδ]
    have hpt : ∀ ω : SeqOutcome 1 1 T T,
        mixGap Set.univ f₁ f₂ lam
          (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
            table2DpoData table2SftData α α T T θ_init ω) ≤ δ / 2 := by
      intro ω
      set θ_dpo := seqPhase1Iter Set.univ (softmaxDpoGrad table2Phi θ_ref 1) table2DpoData α T
        θ_init ω.1 T
      set θ_out := seqPhase2Iter Set.univ (softmaxSftGrad table2Phi) table2SftData α T
        θ_dpo ω.2 T
      have hd1 : |θ_dpo 0 - θ_init 0| ≤ δ / 2 :=
        (seqPhase1Iter_table2_drift_le θ_ref hα hT θ_init ω.1).trans (by linarith)
      have hd2 : |θ_out 0 - θ_dpo 0| ≤ δ / 2 :=
        (seqPhase2Iter_table2_drift_le hα hT θ_dpo ω.2).trans (by linarith)
      have hdist : |θ_out 0 - θ_init 0| ≤ δ := by
        calc
          |θ_out 0 - θ_init 0| = |(θ_out 0 - θ_dpo 0) + (θ_dpo 0 - θ_init 0)| := by ring_nf
          _ ≤ |θ_out 0 - θ_dpo 0| + |θ_dpo 0 - θ_init 0| := abs_add_le _ _
          _ ≤ δ / 2 + δ / 2 := add_le_add hd2 hd1
          _ = δ := by ring
      have hf₁_lip : |f₁ θ_out - f₁ θ_init| ≤ (1 / 2) * |θ_out 0 - θ_init 0| := by
        dsimp [f₁]
        rw [softmaxDpoObj_table2, softmaxDpoObj_table2, exp_neg_half_add_five_eq,
          exp_neg_half_add_five_eq]
        have hdiff_eq : (θ_out 0 / 2 + 5) - (θ_init 0 / 2 + 5) = (1 / 2) * (θ_out 0 - θ_init 0) :=
          by ring
        exact (abs_log_one_add_exp_sub_le _ _).trans (by
          rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      have hf₂_lip : |f₂ θ_out - f₂ θ_init| ≤ (1 / 2) * |θ_out 0 - θ_init 0| := by
        dsimp [f₂]
        rw [softmaxSftObj_table2, softmaxSftObj_table2]
        have hdiff_eq : (-θ_out 0 / 2) - (-θ_init 0 / 2) = -(1 / 2) * (θ_out 0 - θ_init 0) :=
          by ring
        exact (abs_log_one_add_exp_sub_le _ _).trans (by
          rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      have hF_lip : F θ_out - F θ_init ≤ δ / 2 := by
        dsimp [F]
        rw [mixObj_apply, mixObj_apply]
        have h1 : lam * (f₁ θ_out - f₁ θ_init) ≤ lam * ((1 / 2) * δ) :=
          mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hf₁_lip.trans (by linarith))) hlam.1.le
        have h2 : (1 - lam) * (f₂ θ_out - f₂ θ_init) ≤ (1 - lam) * ((1 / 2) * δ) :=
          mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hf₂_lip.trans (by linarith))) (by linarith [hlam.2])
        linarith
      rw [seqOutput_def,
        mixGap_eq_sub_of_isMinOn (Set.mem_univ θ_init) (by simpa [F, f₁, f₂, θ_ref] using hmin)]
      exact hF_lip
    have hint :
        ∫ ω, mixGap Set.univ f₁ f₂ lam
          (seqOutput Set.univ (softmaxDpoGrad table2Phi θ_ref 1) (softmaxSftGrad table2Phi)
            table2DpoData table2SftData α α T T θ_init ω)
          ∂(seqMeasure 1 1 T T) ≤
          ∫ _ : SeqOutcome 1 1 T T, (δ / 2 : ℝ) ∂(seqMeasure 1 1 T T) :=
      integral_mono .of_finite (integrable_const (δ / 2 : ℝ)) hpt
    have hconst : ∫ _ : SeqOutcome 1 1 T T, (δ / 2 : ℝ) ∂(seqMeasure 1 1 T T) = δ / 2 := by
      simp
    linarith [hint, hconst, hδ]

/-- Asymptotic `Ω(1)` formulation (`Asymptotics.IsBigO` lower bound) of the sequential lower
bound: `(fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] (fun T ↦ ∫ ω, mixGap ... ∂(seqMeasure 1 1 T T))`. -/
theorem thm_seq_lower_bound_isBigO {α : ℕ → ℕ → ℝ} (hα₀ : ∀ T t, 0 ≤ α T t)
    (hαM : ∃ M > 0, ∀ T t, α T t ≤ M)
    (hα_sum : Filter.Tendsto (fun T ↦ ∑ t ∈ Finset.Ico 1 T, α T t) Filter.atTop Filter.atTop)
    (θ_init : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop (fun _ : ℕ ↦ (1 : ℝ))
      (fun T : ℕ ↦
        ∫ ω, mixGap Set.univ
          (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) lam
          (seqOutput Set.univ
            (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
            (softmaxSftGrad table2Phi) table2DpoData table2SftData
            (α T) (α T) T T θ_init ω)
          ∂(seqMeasure 1 1 T T)) := by
  obtain ⟨c, hc, T₀, hT₀⟩ := thm_seq_lower_bound hα₀ hαM hα_sum θ_init hlam
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩⟩
  have hle := hT₀ T hT
  have hnn : 0 ≤
      ∫ ω, mixGap Set.univ
        (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam
        (seqOutput Set.univ
          (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
          (softmaxSftGrad table2Phi) table2DpoData table2SftData
          (α T) (α T) T T θ_init ω)
        ∂(seqMeasure 1 1 T T) :=
    le_trans hc.le hle
  rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnn]
  calc
    (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ c⁻¹ *
        ∫ ω, mixGap Set.univ
          (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
          (softmaxSftObj table2Phi table2SftData) lam
          (seqOutput Set.univ
            (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
            (softmaxSftGrad table2Phi) table2DpoData table2SftData
            (α T) (α T) T T θ_init ω)
          ∂(seqMeasure 1 1 T T) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

/-- Sequential lower bound for any horizon-independent bounded non-summable step-size sequence
`α : ℕ → ℝ` (`0 ≤ α t ≤ M` and `¬ Summable α`). -/
theorem thm_seq_lower_bound_seq {α : ℕ → ℝ} (hα₀ : ∀ t, 0 ≤ α t)
    (hαM : ∃ M > 0, ∀ t, α t ≤ M) (hα_nsum : ¬ Summable α)
    (θ_init : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c ≤ ∫ ω, mixGap Set.univ
        (softmaxDpoObj table2Phi (WithLp.toLp 2 ![-10]) 1 table2DpoData)
        (softmaxSftObj table2Phi table2SftData) lam
        (seqOutput Set.univ
          (softmaxDpoGrad table2Phi (WithLp.toLp 2 ![-10]) 1)
          (softmaxSftGrad table2Phi) table2DpoData table2SftData
          α α T T θ_init ω)
        ∂(seqMeasure 1 1 T T) := by
  obtain ⟨M, hM_pos, hM⟩ := hαM
  have hrange : Filter.Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, α t)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hα₀).mp hα_nsum
  have hsum_ico : Filter.Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Ico 1 T, α t)
      Filter.atTop Filter.atTop := by
    have hsub : Filter.Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, α t) - α 0)
        Filter.atTop Filter.atTop :=
      hrange.atTop_add tendsto_const_nhds
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    rw [Finset.sum_Ico_eq_sub α hT, Finset.sum_range_one]
  exact thm_seq_lower_bound (fun _ t ↦ hα₀ t) ⟨M, hM_pos, fun _ t ↦ hM t⟩ hsum_ico θ_init hlam

end GeneralLowerBound

end Papers.arxiv_2410_15483

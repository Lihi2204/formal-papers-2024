module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05564.EpochRecursion
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moment Bounds and Conditional Profit for Algorithm 3

Establishes `L²` submartingale bounds for `martS` and `martGamma`, first- and second-moment bounds
for the nonnegative drift `driftGamma`, polynomial-tail epoch-length bounds, a.s. support of
realized outcomes, and conditional epoch profit `𝔼[β_k | ℱ_k] = Ψ(γ_k, s_k)` for `arXiv:2407.05564`.

## Source correspondence

- Martingale variance and drift moment bounds: `arxiv.tex`.
- Conditional epoch profit: `arxiv.tex`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section OneStepMoments

private lemma sum_A_delta_abs_le {N M : ℕ} (model : MNLAssortmentModel N M) {A₀ B₀ : ℝ}
    (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    {K : ℕ} {x : Fin N → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    (j : Fin M) (SL : Finset (Fin N) × List (Fin N)) :
    |∑ i : Fin N, model.A i j * epochDelta model x SL i| ≤
      A₀ * (1 + B₀ * (K : ℝ)) * ((SL.2.length + 1 : ℕ) : ℝ) := by
  have hsum1 : ∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ) ≤
      A₀ * ((SL.2.length + 1 : ℕ) : ℝ) := by
    calc ∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ)
        ≤ ∑ i : Fin N, A₀ * (epochItemCount SL.2 i : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hA₀ i j) (Nat.cast_nonneg _)
      _ = A₀ * (SL.2.length : ℝ) := by rw [← Finset.mul_sum, ← Nat.cast_sum, sum_epochItemCount]
      _ ≤ A₀ * ((SL.2.length + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hA₀_nn
          exact_mod_cast Nat.le_succ SL.2.length
  have hsum2 : ∑ i : Fin N, model.A i j * (model.v i * x i) ≤ A₀ * (B₀ * (K : ℝ)) := by
    calc ∑ i : Fin N, model.A i j * (model.v i * x i)
        ≤ ∑ i : Fin N, (A₀ * B₀) * x i := Finset.sum_le_sum fun i _ ↦ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hA₀ i j) (hB₀ i) (model.v_pos i).le hA₀_nn) (hx01 i).1
      _ = A₀ * B₀ * ∑ i : Fin N, x i := by rw [← Finset.mul_sum]
      _ ≤ A₀ * (B₀ * (K : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxK hB₀_nn) hA₀_nn
  have h1_nn : 0 ≤ ∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.A_nonneg i j) (Nat.cast_nonneg _)
  have h2_nn : 0 ≤ ∑ i : Fin N, model.A i j * (model.v i * x i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (model.A_nonneg i j) (mul_nonneg (model.v_pos i).le (hx01 i).1)
  have hrew : ∑ i : Fin N, model.A i j * epochDelta model x SL i =
      (∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ)) -
        (∑ i : Fin N, model.A i j * (model.v i * x i)) := by
    simp [epochDelta_def, mul_sub, Finset.sum_sub_distrib]
  have hge1 : (1 : ℝ) ≤ ((SL.2.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos SL.2.length
  rw [hrew, abs_le]
  constructor <;> nlinarith [mul_nonneg hA₀_nn (mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K))]

private lemma epochDeltaSum_abs_le {N M : ℕ} (model : MNLAssortmentModel N M) {B₀ : ℝ}
    (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    {K : ℕ} {x : Fin N → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    (SL : Finset (Fin N) × List (Fin N)) :
    |epochDeltaSum model x SL| ≤ (1 + B₀ * (K : ℝ)) * ((SL.2.length + 1 : ℕ) : ℝ) := by
  have hvx_nn : 0 ≤ ∑ i : Fin N, model.v i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.v_pos i).le (hx01 i).1
  have hvx_le : ∑ i : Fin N, model.v i * x i ≤ B₀ * (K : ℝ) := by
    calc ∑ i : Fin N, model.v i * x i
        ≤ ∑ i : Fin N, B₀ * x i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hB₀ i) (hx01 i).1
      _ = B₀ * ∑ i : Fin N, x i := by rw [← Finset.mul_sum]
      _ ≤ B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK hB₀_nn
  have hlen : (SL.2.length : ℝ) ≤ ((SL.2.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  have hge1 : (1 : ℝ) ≤ ((SL.2.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos SL.2.length
  rw [epochDeltaSum_eq_length_sub, abs_le]
  constructor <;> nlinarith

private lemma epochResNum_abs_le {N M : ℕ} (model : MNLAssortmentModel N M) {A₀ B₀ : ℝ}
    (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    {K : ℕ} {γ : Fin M → ℝ} (hγ : ∀ j, 0 ≤ γ j) {x : Fin N → ℝ}
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    (j : Fin M) (SL : Finset (Fin N) × List (Fin N)) :
    |epochResNum model A₀ B₀ K γ x SL j| ≤
      A₀ * (1 + B₀ * (K : ℝ)) ^ 2 * ((SL.2.length + 1 : ℕ) : ℝ) := by
  have h1 := sum_A_delta_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hx01 hxK j SL
  have h2 := epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL
  have hmin : |min (γ j) (A₀ * B₀ * (K : ℝ))| ≤ A₀ * B₀ * (K : ℝ) := by
    rw [abs_of_nonneg (le_min (hγ j) (by positivity))]
    exact min_le_right _ _
  rw [epochResNum_def]
  have htri : |(∑ i : Fin N, model.A i j * epochDelta model x SL i) -
      min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL| ≤
      |∑ i : Fin N, model.A i j * epochDelta model x SL i| +
        |min (γ j) (A₀ * B₀ * (K : ℝ))| * |epochDeltaSum model x SL| := by
    calc |(∑ i : Fin N, model.A i j * epochDelta model x SL i) -
          min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL|
        ≤ |∑ i : Fin N, model.A i j * epochDelta model x SL i - 0| +
            |0 - min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL| := abs_sub_le _ 0 _
      _ = |∑ i : Fin N, model.A i j * epochDelta model x SL i| +
            |min (γ j) (A₀ * B₀ * (K : ℝ))| * |epochDeltaSum model x SL| := by
          rw [sub_zero, zero_sub, abs_neg, abs_mul]
  refine htri.trans ?_
  have hm : |min (γ j) (A₀ * B₀ * (K : ℝ))| * |epochDeltaSum model x SL| ≤
      (A₀ * B₀ * (K : ℝ)) * ((1 + B₀ * (K : ℝ)) * ((SL.2.length + 1 : ℕ) : ℝ)) :=
    mul_le_mul hmin h2 (abs_nonneg _) (by positivity)
  nlinarith

private lemma sampleEpochPMF_expect_epochResNum_sq {N M : ℕ} (model : MNLAssortmentModel N M)
    (K : ℕ) {γ : Fin M → ℝ} (hγ : ∀ j, 0 ≤ γ j) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {A₀ B₀ : ℝ} (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀) (j : Fin M) :
    Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 2) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 2) ≤
        2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 := by
  let C : ℝ := A₀ * (1 + B₀ * (K : ℝ)) ^ 2
  have hsumR : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochResNum model A₀ B₀ K γ x SL j) ^ 2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (C ^ 2) 2 (sq_nonneg _) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL) 2
  have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
      ((A₀ * (1 + B₀ * (K : ℝ))) ^ 2) 2 (sq_nonneg _) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sum_A_delta_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hx01 hxK j SL) 2
  have hsum2 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochDeltaSum model x SL) ^ 2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
      ((1 + B₀ * (K : ℝ)) ^ 2) 2 (sq_nonneg _) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL) 2
  refine ⟨hsumR, ?_⟩
  set c := min (γ j) (A₀ * B₀ * (K : ℝ))
  have hc0 : 0 ≤ c := le_min (hγ j) (by positivity)
  have hc_le : c ≤ A₀ * B₀ * (K : ℝ) := min_le_right _ _
  have hpt : ∀ SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochResNum model A₀ B₀ K γ x SL j) ^ 2 ≤
      2 * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 2) +
      (2 * c ^ 2) * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochDeltaSum model x SL) ^ 2) := fun SL ↦ by
    rw [epochResNum_def]
    have hsq : ((∑ i : Fin N, model.A i j * epochDelta model x SL i) -
          c * epochDeltaSum model x SL) ^ 2 ≤
        2 * (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 2 +
          2 * c ^ 2 * (epochDeltaSum model x SL) ^ 2 := by
      nlinarith [sq_nonneg ((∑ i : Fin N, model.A i j * epochDelta model x SL i) +
        c * epochDeltaSum model x SL)]
    calc ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          ((∑ i : Fin N, model.A i j * epochDelta model x SL i) -
            c * epochDeltaSum model x SL) ^ 2
        ≤ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
            (2 * (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 2 +
              2 * c ^ 2 * (epochDeltaSum model x SL) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      _ = _ := by ring
  have hts := Summable.tsum_le_tsum hpt hsumR ((hsum1.mul_left 2).add (hsum2.mul_left (2 * c ^ 2)))
  rw [Summable.tsum_add (hsum1.mul_left 2) (hsum2.mul_left (2 * c ^ 2)), tsum_mul_left,
    tsum_mul_left] at hts
  have hb1 := sampleEpochPMF_expect_resource_delta_sq_le model K x hx01 hxK hA₀_nn hB₀_nn hA₀ hB₀ j
  have hb2 := sampleEpochPMF_expect_deltaSum_sq_le model K x hx01 hxK hB₀_nn hB₀
  have hc2 : c ^ 2 ≤ (A₀ * B₀ * (K : ℝ)) ^ 2 := pow_le_pow_left₀ hc0 hc_le 2
  have hmul : 2 * (A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) +
      2 * (A₀ * B₀ * (K : ℝ)) ^ 2 * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) =
      2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + (B₀ * (K : ℝ)) ^ 2) := by ring
  have h1sq : 1 + (B₀ * (K : ℝ)) ^ 2 ≤ (1 + B₀ * (K : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)]
  calc (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 2)
      ≤ 2 * (A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) +
          2 * c ^ 2 * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) := by
        refine hts.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 zero_le_two) ?_)
        exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ 2 * (A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) +
          2 * (A₀ * B₀ * (K : ℝ)) ^ 2 * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) := by
        gcongr
    _ = 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + (B₀ * (K : ℝ)) ^ 2) := hmul
    _ ≤ 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 := by
        gcongr

private lemma sampleEpochPMF_expect_epochResNum_pow_four {N M : ℕ} (model : MNLAssortmentModel N M)
    (K : ℕ) {γ : Fin M → ℝ} (hγ : ∀ j, 0 ≤ γ j) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {A₀ B₀ : ℝ} (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀) (j : Fin M) :
    Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 4) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 4) ≤
        1600 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 8 := by
  let C : ℝ := A₀ * (1 + B₀ * (K : ℝ)) ^ 2
  have hsumR4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochResNum model A₀ B₀ K γ x SL j) ^ 4) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (C ^ 4) 4 (by positivity) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL) 4
  have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 4) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
      ((A₀ * (1 + B₀ * (K : ℝ))) ^ 4) 4 (by positivity) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sum_A_delta_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hx01 hxK j SL) 4
  have hsum2 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochDeltaSum model x SL) ^ 4) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
      ((1 + B₀ * (K : ℝ)) ^ 4) 4 (by positivity) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL) 4
  refine ⟨hsumR4, ?_⟩
  set c := min (γ j) (A₀ * B₀ * (K : ℝ))
  have hc0 : 0 ≤ c := le_min (hγ j) (by positivity)
  have hc_le : c ≤ A₀ * B₀ * (K : ℝ) := min_le_right _ _
  have hpt : ∀ SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochResNum model A₀ B₀ K γ x SL j) ^ 4 ≤
      8 * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 4) +
      (8 * c ^ 4) * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochDeltaSum model x SL) ^ 4) := fun SL ↦ by
    rw [epochResNum_def]
    set a := ∑ i : Fin N, model.A i j * epochDelta model x SL i
    set b := c * epochDeltaSum model x SL
    have hnn : 0 ≤ (a + b) ^ 2 * ((a - b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by positivity
    have h4 : (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b]
    calc ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (a - b) ^ 4
        ≤ ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (8 * a ^ 4 + 8 * b ^ 4) :=
          mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg
      _ = 8 * (((sampleEpochPMF model K x hx01 hxK) SL).toReal * a ^ 4) +
            8 * c ^ 4 * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (epochDeltaSum model x SL) ^ 4) := by simp only [b]; ring
  have hts := Summable.tsum_le_tsum hpt hsumR4 ((hsum1.mul_left 8).add (hsum2.mul_left (8 * c ^ 4)))
  rw [Summable.tsum_add (hsum1.mul_left 8) (hsum2.mul_left (8 * c ^ 4)), tsum_mul_left,
    tsum_mul_left] at hts
  have hb1 := sampleEpochPMF_expect_weighted_delta_pow_four_le model K x hx01 hxK
    hB₀_nn hA₀_nn hB₀ (fun i ↦ model.A_nonneg i j) (fun i ↦ hA₀ i j)
  have hb2 : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochDeltaSum model x SL) ^ 4) ≤ 200 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    simpa [epochDeltaSum_def, one_mul, one_pow] using
      sampleEpochPMF_expect_weighted_delta_pow_four_le model K x hx01 hxK
        (c := fun _ ↦ (1 : ℝ)) (C₀ := 1) hB₀_nn zero_le_one hB₀ (fun _ ↦ zero_le_one)
        (fun _ ↦ le_rfl)
  have hc4 : c ^ 4 ≤ (A₀ * B₀ * (K : ℝ)) ^ 4 := pow_le_pow_left₀ hc0 hc_le 4
  have hBK4 : (B₀ * (K : ℝ)) ^ 4 ≤ (1 + B₀ * (K : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hone4 : (1 : ℝ) ≤ (1 + B₀ * (K : ℝ)) ^ 4 := by
    have : (1 : ℝ) ≤ 1 + B₀ * (K : ℝ) := by
      linarith [mul_nonneg hB₀_nn (Nat.cast_nonneg (α := ℝ) K)]
    exact one_le_pow₀ this
  calc (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochResNum model A₀ B₀ K γ x SL j) ^ 4)
      ≤ 8 * (200 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4) +
          8 * c ^ 4 * (200 * (1 + B₀ * (K : ℝ)) ^ 4) := by
        refine hts.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num)) ?_)
        exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ 8 * (200 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4) +
          8 * (A₀ * B₀ * (K : ℝ)) ^ 4 * (200 * (1 + B₀ * (K : ℝ)) ^ 4) := by gcongr
    _ = 1600 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 + (B₀ * (K : ℝ)) ^ 4) := by ring
    _ ≤ 1600 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        gcongr
        nlinarith [pow_nonneg (by positivity : 0 ≤ B₀ * (K : ℝ)) 3,
          sq_nonneg (B₀ * (K : ℝ))]
    _ = 1600 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 8 := by ring

private lemma sampleEpochPMF_expect_epochLength_sq {N M : ℕ} (model : MNLAssortmentModel N M)
    (K : ℕ) (x : Fin N → ℝ) (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochLength SL.2 : ℝ) ^ 2) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochLength SL.2 : ℝ) ^ 2) ≤
        9 * (1 + B₀ * (K : ℝ)) ^ 2 := by
  have hsumM : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochLength SL.2 : ℝ) ^ 2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 2 zero_le_one fun SL ↦ by
      rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 SL.2.length, one_mul]
  have hsumD : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochDeltaSum model x SL) ^ 2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK ((1 + B₀ * (K : ℝ)) ^ 2) 2
      (sq_nonneg _) fun SL ↦ by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL) 2
  have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal) :=
    ENNReal.summable_toReal (by rw [(sampleEpochPMF model K x hx01 hxK).tsum_coe]; simp)
  refine ⟨hsumM, ?_⟩
  have hden : mnlDenom model x ≤ 1 + B₀ * (K : ℝ) := by
    rw [mnlDenom_def]
    calc 1 + ∑ i : Fin N, model.v i * x i
        ≤ 1 + ∑ i : Fin N, B₀ * x i := add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hB₀ i) (hx01 i).1)
      _ = 1 + B₀ * ∑ i : Fin N, x i := by rw [← Finset.mul_sum]
      _ ≤ 1 + B₀ * (K : ℝ) := by gcongr
  have hden2 : (mnlDenom model x) ^ 2 ≤ (1 + B₀ * (K : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mnlDenom_pos model fun i ↦ (hx01 i).1).le hden 2
  have hpt : ∀ SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochLength SL.2 : ℝ) ^ 2 ≤
      2 * (((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochDeltaSum model x SL) ^ 2) +
      (2 * (mnlDenom model x) ^ 2) * ((sampleEpochPMF model K x hx01 hxK) SL).toReal := fun SL ↦ by
    have h := epochDeltaSum_eq_epochLength_sub_mnlDenom model x SL
    have hsq : (epochLength SL.2 : ℝ) ^ 2 ≤
        2 * (epochDeltaSum model x SL) ^ 2 + 2 * (mnlDenom model x) ^ 2 := by
      nlinarith [sq_nonneg (epochDeltaSum model x SL - mnlDenom model x)]
    calc ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochLength SL.2 : ℝ) ^ 2
        ≤ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
            (2 * (epochDeltaSum model x SL) ^ 2 + 2 * (mnlDenom model x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      _ = _ := by ring
  have hts := Summable.tsum_le_tsum hpt hsumM
    ((hsumD.mul_left 2).add (hsum1.mul_left (2 * (mnlDenom model x) ^ 2)))
  rw [Summable.tsum_add (hsumD.mul_left 2) (hsum1.mul_left _), tsum_mul_left, tsum_mul_left] at hts
  have htot : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal) = 1 := by
    have h := ENNReal.tsum_toReal_eq (fun SL ↦ (sampleEpochPMF model K x hx01 hxK).apply_ne_top SL)
    simpa [(sampleEpochPMF model K x hx01 hxK).tsum_coe] using h.symm
  have hbD := sampleEpochPMF_expect_deltaSum_sq_le model K x hx01 hxK hB₀_nn hB₀
  have hBK : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
    have h1 : B₀ * (K : ℝ) ≤ 1 + B₀ * (K : ℝ) := by linarith
    have h2 : 1 + 2 * B₀ * (K : ℝ) ≤ 2 * (1 + B₀ * (K : ℝ)) := by linarith
    have hnn1 : 0 ≤ B₀ * (K : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 + 2 * B₀ * (K : ℝ) := by positivity
    nlinarith [mul_le_mul h1 h2 hnn2 (by positivity)]
  rw [htot, mul_one] at hts
  nlinarith [sq_nonneg (1 + B₀ * (K : ℝ))]

end OneStepMoments

section MartingaleBounds

lemma martS_martingale_and_sq_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀)
    (hB₀ : ∀ i, model.v i ≤ B₀) :
    let P := resolveMeasure model K T C₀ τ₀
    Martingale (martS model K T C₀ τ₀) Filtration.piLE P ∧
      Submartingale (fun m ω ↦ (martS model K T C₀ τ₀ m ω) ^ 2) Filtration.piLE P ∧
      (∀ m, Integrable (fun ω ↦ (martS model K T C₀ τ₀ m ω) ^ 2) P) ∧
      (∀ {m : ℕ}, m < τ₀ →
        ∫ ω, (martS model K T C₀ τ₀ m ω) ^ 2 ∂P ≤
          2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / ((τ₀ - m : ℕ) : ℝ)) := by
  let P := resolveMeasure model K T C₀ τ₀
  let F : (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ := fun k h e ↦
    if ActivePrefix model K T C₀ τ₀ k h then
      epochDeltaSum model (epochXHist model K T C₀ τ₀ k h) (e.assortment, e.purchases) /
        ((τ₀ - k - 1 : ℕ) : ℝ)
    else 0
  have hF_sq : ∀ k h,
      Integrable (fun e ↦ (F k h e) ^ 2) (resolveKernel model K T C₀ τ₀ k h) ∧
      Integrable (F k h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, F k h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0 ∧
      ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤
        if k < τ₀ then
          B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2)
        else 0 := by
    intro k h
    by_cases ha : ActivePrefix model K T C₀ τ₀ k h
    · have hk : k < τ₀ := ha.k_lt_tau0
      have hd1 : 1 ≤ τ₀ - k - 1 := by have := ha.lt_tau0; omega
      have hd_pos : (0 : ℝ) < ((τ₀ - k - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
      set x := epochXHist model K T C₀ τ₀ k h
      have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
      have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
      have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(epochDeltaSum model x SL) / ((τ₀ - k - 1 : ℕ) : ℝ)|) := by
        refine (summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
          ((1 + B₀ * (K : ℝ)) / ((τ₀ - k - 1 : ℕ) : ℝ)) 1 (by positivity) fun SL ↦ ?_)
        rw [abs_of_nonneg (abs_nonneg _), abs_div, abs_of_pos hd_pos, pow_one]
        calc |epochDeltaSum model x SL| / ((τ₀ - k - 1 : ℕ) : ℝ)
            ≤ (1 + B₀ * (K : ℝ)) * ((SL.2.length + 1 : ℕ) : ℝ) / ((τ₀ - k - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL)
                hd_pos.le
          _ = (1 + B₀ * (K : ℝ)) / ((τ₀ - k - 1 : ℕ) : ℝ) * ((SL.2.length + 1 : ℕ) : ℝ) := by
              ring
      have hsum2 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(epochDeltaSum model x SL / ((τ₀ - k - 1 : ℕ) : ℝ)) ^ 2|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
          (((1 + B₀ * (K : ℝ)) / ((τ₀ - k - 1 : ℕ) : ℝ)) ^ 2) 2 (sq_nonneg _) fun SL ↦ by
          rw [abs_of_nonneg (abs_nonneg _), abs_pow, ← mul_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_div, abs_of_pos hd_pos]
          calc |epochDeltaSum model x SL| / ((τ₀ - k - 1 : ℕ) : ℝ)
              ≤ (1 + B₀ * (K : ℝ)) * ((SL.2.length + 1 : ℕ) : ℝ) / ((τ₀ - k - 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (epochDeltaSum_abs_le model hB₀_nn hB₀ hx01 hxK SL)
                  hd_pos.le
            _ = _ := by ring
      have hF_eq : ∀ SL, F k h ⟨SL.1, SL.2⟩ =
          epochDeltaSum model x SL / ((τ₀ - k - 1 : ℕ) : ℝ) := fun SL ↦ by
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
      obtain ⟨hInt1, hEq1⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F k h)
        (hsum1.congr fun SL ↦ by dsimp only [x]; rw [hF_eq])
      obtain ⟨hInt2, hEq2⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (F k h e) ^ 2) (hsum2.congr fun SL ↦ by dsimp only [x]; rw [hF_eq])
      have h0 : ∫ e, F k h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0 := by
        rw [hEq1]
        have hlem := (lem_delta_centered model K x hx01 hxK).2.1
        have hrew : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * F k h ⟨SL.1, SL.2⟩) =
            (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              epochDeltaSum model x SL) * (((τ₀ - k - 1 : ℕ) : ℝ))⁻¹ := by
          rw [← tsum_mul_right]
          exact tsum_congr fun SL ↦ by
            dsimp only [x]; rw [hF_eq, div_eq_mul_inv, mul_assoc]
        rw [hrew, hlem.2, zero_mul]
      have hbd2 : ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤
          B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) := by
        rw [hEq2]
        have hts : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal *
              (F k h ⟨SL.1, SL.2⟩) ^ 2) =
            (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (epochDeltaSum model x SL) ^ 2) / ((τ₀ - k - 1 : ℕ) : ℝ) ^ 2 := by
          rw [← tsum_div_const]
          exact tsum_congr fun SL ↦ by
            dsimp only [x]; rw [hF_eq, div_pow, mul_div_assoc']
        rw [hts]
        exact div_le_div_of_nonneg_right
          (sampleEpochPMF_expect_deltaSum_sq_le model K x hx01 hxK hB₀_nn hB₀) (sq_nonneg _)
      exact ⟨hInt2, hInt1, h0, by simpa [hk] using hbd2⟩
    · have hzero : F k h = 0 := by ext e; simp [F, ha]
      refine ⟨by simp [hzero], by simp [hzero], by simp [hzero], ?_⟩
      simp only [hzero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      by_cases hk : k < τ₀
      · simp only [hk, ↓reduceIte]; positivity
      · simp [hk]
  have hbd2 : ∀ k, ∃ C₂ : ℝ, ∀ h,
      ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₂ := fun k ↦
    ⟨if k < τ₀ then
        B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) else 0,
      fun h ↦ (hF_sq k h).2.2.2⟩
  have hbd1 : ∀ k, ∃ C₁ : ℝ, ∀ h,
      ∫ e, ‖F k h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₁ := fun k ↦ by
    obtain ⟨C₂, hC₂⟩ := hbd2 k
    refine ⟨Real.sqrt (max C₂ 0), fun h ↦ ?_⟩
    set κ := resolveKernel model K T C₀ τ₀ k h
    have hcs := integral_mul_le_sqrt
      (by simpa [Real.norm_eq_abs, sq_abs] using (hF_sq k h).1 :
        Integrable (fun e ↦ (‖F k h e‖) ^ 2) κ)
      (integrable_const ((1 : ℝ) ^ 2)) ((hF_sq k h).2.1.norm.mul_const 1)
    have hid1 : Real.sqrt (∫ _ : EpochOutcome N, (1 : ℝ) ^ 2 ∂κ) = 1 := by
      simp [κ, MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
    have hsq : ∫ e, ‖F k h e‖ ∂κ ≤ Real.sqrt (∫ e, (F k h e) ^ 2 ∂κ) := by
      simpa [hid1, Real.norm_eq_abs, sq_abs, mul_one] using hcs
    exact hsq.trans (Real.sqrt_le_sqrt ((hC₂ h).trans (le_max_left _ _)))
  obtain ⟨hmart, hsub, hM2_int, hvar⟩ := sum_oneStep_martingale_sq model K T C₀ τ₀ F
    (fun k h ↦ (hF_sq k h).2.1) (fun k h ↦ (hF_sq k h).1) hbd1 hbd2 (fun k h ↦ (hF_sq k h).2.2.1)
  have heq_proc : (fun m ω ↦ ∑ k ∈ Finset.range m, F k (frestrictLe k ω) (ω (k + 1))) =
      martS model K T C₀ τ₀ := by
    funext m ω
    rw [martS_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [martDeltaS_def, epochOutcomeSL_def]
  rw [heq_proc] at hmart hsub hM2_int hvar
  refine ⟨hmart, hsub, hM2_int, fun {m} hm ↦ ?_⟩
  rw [hvar m]
  have hterm : ∀ k ∈ Finset.range m,
      ∫ ω, (F k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P ≤
        B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) := by
    intro k hk
    have hk_lt : k < τ₀ := lt_trans (Finset.mem_range.mp hk) hm
    obtain ⟨C₂, hC₂⟩ := hbd2 k
    have hnorm : Integrable
        (fun h ↦ ∫ e, ‖(F k h e) ^ 2‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const C₂).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      have hnn : 0 ≤ ∫ e, ‖(F k h e) ^ 2‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hC₂ h
    rw [cond_oneStep_integral model K T C₀ τ₀ k (fun h e ↦ (F k h e) ^ 2)
      (fun h ↦ (hF_sq k h).1) hnorm]
    calc ∫ h, (∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h))
          ∂(P.map (frestrictLe k))
        ≤ ∫ _h, B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2)
            ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const _) fun h ↦ ?_
          · refine (integrable_const C₂).mono'
              StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
            filter_upwards with h'
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact hC₂ h'
          · simpa [hk_lt] using (hF_sq k h).2.2.2
      _ = B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  calc ∑ k ∈ Finset.range m, ∫ ω, (F k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range m,
          B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) *
            (1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk ↦ (hterm k hk).trans_eq (by ring)
    _ = B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) *
          ∑ k ∈ Finset.range m, 1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (2 / ((τ₀ - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_sub_le_two_div hm) (by positivity)
    _ = 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) / ((τ₀ - m : ℕ) : ℝ) := by ring

lemma martGamma_martingale_and_sq_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {A₀ B₀ : ℝ} (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀) (j : Fin M) :
    let P := resolveMeasure model K T C₀ τ₀
    Martingale (fun m ω ↦ martGamma model K T C₀ τ₀ A₀ B₀ m j ω) Filtration.piLE P ∧
      Submartingale (fun m ω ↦ (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) Filtration.piLE P ∧
      (∀ m, Integrable (fun ω ↦ (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) P) ∧
      (∀ {m : ℕ}, m < τ₀ →
        ∫ ω, (martGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2 ∂P ≤
          2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) *
            (1 + B₀ * (K : ℝ)) ^ 2 / ((τ₀ - m : ℕ) : ℝ)) := by
  let P := resolveMeasure model K T C₀ τ₀
  let F : (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ := fun k h e ↦
    if ActivePrefix model K T C₀ τ₀ k h then
      epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
        (epochXHist model K T C₀ τ₀ k h) (e.assortment, e.purchases) j / (tRemHist T k h : ℝ)
    else 0
  let Bnd : ℝ := 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2
  have hF_sq : ∀ k h,
      Integrable (fun e ↦ (F k h e) ^ 2) (resolveKernel model K T C₀ τ₀ k h) ∧
      Integrable (F k h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, F k h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0 ∧
      ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤
        if k < τ₀ then Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) else 0 := by
    intro k h
    by_cases ha : ActivePrefix model K T C₀ τ₀ k h
    · have hk : k < τ₀ := ha.k_lt_tau0
      have htk_pos : (0 : ℝ) < (tRemHist T k h : ℝ) :=
        Int.cast_pos.mpr ((activePrefix_iff model K T C₀ τ₀ k h).mp ha).2.1
      have htk_ge : ((τ₀ - k : ℕ) : ℝ) ≤ (tRemHist T k h : ℝ) := ha.tRemHist_ge_real
      have hγ := ha.epochGammaHist_nonneg
      set γ := epochGammaHist model T C₀ k h
      set x := epochXHist model K T C₀ τ₀ k h
      have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
      have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
      have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(epochResNum model A₀ B₀ K γ x SL j) / (tRemHist T k h : ℝ)|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
          (A₀ * (1 + B₀ * (K : ℝ)) ^ 2 / (tRemHist T k h : ℝ)) 1 (by positivity) fun SL ↦ by
          rw [abs_of_nonneg (abs_nonneg _), abs_div, abs_of_pos htk_pos, pow_one]
          calc |epochResNum model A₀ B₀ K γ x SL j| / (tRemHist T k h : ℝ)
              ≤ A₀ * (1 + B₀ * (K : ℝ)) ^ 2 * ((SL.2.length + 1 : ℕ) : ℝ) /
                  (tRemHist T k h : ℝ) :=
                div_le_div_of_nonneg_right
                  (epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL) htk_pos.le
            _ = _ := by ring
      have hsum2 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(epochResNum model A₀ B₀ K γ x SL j / (tRemHist T k h : ℝ)) ^ 2|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK
          ((A₀ * (1 + B₀ * (K : ℝ)) ^ 2 / (tRemHist T k h : ℝ)) ^ 2) 2 (sq_nonneg _)
          fun SL ↦ by
            rw [abs_of_nonneg (abs_nonneg _), abs_pow, ← mul_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rw [abs_div, abs_of_pos htk_pos]
            calc |epochResNum model A₀ B₀ K γ x SL j| / (tRemHist T k h : ℝ)
                ≤ A₀ * (1 + B₀ * (K : ℝ)) ^ 2 * ((SL.2.length + 1 : ℕ) : ℝ) /
                    (tRemHist T k h : ℝ) :=
                  div_le_div_of_nonneg_right
                    (epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL) htk_pos.le
              _ = _ := by ring
      have hF_eq : ∀ SL, F k h ⟨SL.1, SL.2⟩ =
          epochResNum model A₀ B₀ K γ x SL j / (tRemHist T k h : ℝ) := fun SL ↦ by
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
      obtain ⟨hInt1, hEq1⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F k h)
        (hsum1.congr fun SL ↦ by dsimp only [x, γ]; rw [hF_eq])
      obtain ⟨hInt2, hEq2⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (F k h e) ^ 2) (hsum2.congr fun SL ↦ by dsimp only [x, γ]; rw [hF_eq])
      have h0 : ∫ e, F k h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0 := by
        rw [hEq1]
        have hlem := lem_delta_centered model K x hx01 hxK
        have hsumA : ∀ i : Fin N, Summable
            (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (model.A i j * epochDelta model x SL i)) := fun i ↦
          ((hlem.1 i).1.mul_left (model.A i j)).congr fun SL ↦ by ring
        have hsumC : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
            (min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL)) :=
          (hlem.2.1.1.mul_left (min (γ j) (A₀ * B₀ * (K : ℝ)))).congr fun SL ↦ by ring
        have hres0 : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
            epochResNum model A₀ B₀ K γ x SL j) = 0 := by
          have hpt : (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              epochResNum model A₀ B₀ K γ x SL j) =
              (fun SL ↦ (∑ i : Fin N, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
                (model.A i j * epochDelta model x SL i)) -
                ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
                  (min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL)) := by
            funext SL; rw [epochResNum_def, mul_sub, Finset.mul_sum]
          rw [hpt, Summable.tsum_sub (summable_sum fun i _ ↦ hsumA i) hsumC,
            Summable.tsum_finsetSum fun i _ ↦ hsumA i]
          have hs1 : (∑ i : Fin N, ∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (model.A i j * epochDelta model x SL i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [show (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
                    (model.A i j * epochDelta model x SL i)) =
                  fun SL ↦ model.A i j *
                    (((sampleEpochPMF model K x hx01 hxK) SL).toReal * epochDelta model x SL i) by
                  funext SL; ring, tsum_mul_left, (hlem.1 i).2, mul_zero]
          have hs2 : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL)) = 0 := by
            rw [show (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
                  (min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL)) =
                fun SL ↦ min (γ j) (A₀ * B₀ * (K : ℝ)) *
                  (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
                    epochDeltaSum model x SL) by
                funext SL; ring, tsum_mul_left, hlem.2.1.2, mul_zero]
          rw [hs1, hs2, sub_zero]
        have hrew : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * F k h ⟨SL.1, SL.2⟩) =
            (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              epochResNum model A₀ B₀ K γ x SL j) * (tRemHist T k h : ℝ)⁻¹ := by
          rw [← tsum_mul_right]
          exact tsum_congr fun SL ↦ by
            dsimp only [x, γ]; rw [hF_eq, div_eq_mul_inv, mul_assoc]
        rw [hrew, hres0, zero_mul]
      have hbd2 : ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤
          Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by
        rw [hEq2]
        have hrew : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal *
              (F k h ⟨SL.1, SL.2⟩) ^ 2) =
            (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (epochResNum model A₀ B₀ K γ x SL j) ^ 2) / (tRemHist T k h : ℝ) ^ 2 := by
          rw [← tsum_div_const]
          exact tsum_congr fun SL ↦ by
            dsimp only [x, γ]; rw [hF_eq, div_pow, mul_div_assoc']
        rw [hrew]
        have hsq := (sampleEpochPMF_expect_epochResNum_sq model K hγ x hx01 hxK
          hA₀_nn hB₀_nn hA₀ hB₀ j).2
        have hden_pos : (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) ^ 2 := by
          have : 0 < τ₀ - k := by omega
          positivity
        calc (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
              (epochResNum model A₀ B₀ K γ x SL j) ^ 2) / (tRemHist T k h : ℝ) ^ 2
            ≤ Bnd / (tRemHist T k h : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ ≤ Bnd / ((τ₀ - k : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by dsimp only [Bnd]; positivity) hden_pos
                (pow_le_pow_left₀ (Nat.cast_nonneg _) htk_ge 2)
      exact ⟨hInt2, hInt1, h0, by simpa [hk] using hbd2⟩
    · have hzero : F k h = 0 := by ext e; simp [F, ha]
      refine ⟨by simp [hzero], by simp [hzero], by simp [hzero], ?_⟩
      simp only [hzero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      by_cases hk : k < τ₀
      · simp only [hk, ↓reduceIte]; dsimp only [Bnd]; positivity
      · simp [hk]
  have hbd2 : ∀ k, ∃ C₂ : ℝ, ∀ h,
      ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₂ := fun k ↦
    ⟨if k < τ₀ then Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) else 0, fun h ↦ (hF_sq k h).2.2.2⟩
  have hbd1 : ∀ k, ∃ C₁ : ℝ, ∀ h,
      ∫ e, ‖F k h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₁ := fun k ↦ by
    obtain ⟨C₂, hC₂⟩ := hbd2 k
    refine ⟨Real.sqrt (max C₂ 0), fun h ↦ ?_⟩
    set κ := resolveKernel model K T C₀ τ₀ k h
    have hcs := integral_mul_le_sqrt
      (by simpa [Real.norm_eq_abs, sq_abs] using (hF_sq k h).1 :
        Integrable (fun e ↦ (‖F k h e‖) ^ 2) κ)
      (integrable_const ((1 : ℝ) ^ 2)) ((hF_sq k h).2.1.norm.mul_const 1)
    have hid1 : Real.sqrt (∫ _ : EpochOutcome N, (1 : ℝ) ^ 2 ∂κ) = 1 := by
      simp [κ, MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
    have hsq : ∫ e, ‖F k h e‖ ∂κ ≤ Real.sqrt (∫ e, (F k h e) ^ 2 ∂κ) := by
      simpa [hid1, Real.norm_eq_abs, sq_abs, mul_one] using hcs
    exact hsq.trans (Real.sqrt_le_sqrt ((hC₂ h).trans (le_max_left _ _)))
  obtain ⟨hmart, hsub, hM2_int, hvar⟩ := sum_oneStep_martingale_sq model K T C₀ τ₀ F
    (fun k h ↦ (hF_sq k h).2.1) (fun k h ↦ (hF_sq k h).1) hbd1 hbd2 (fun k h ↦ (hF_sq k h).2.2.1)
  have heq_proc : (fun m ω ↦ ∑ k ∈ Finset.range m, F k (frestrictLe k ω) (ω (k + 1))) =
      fun m ω ↦ martGamma model K T C₀ τ₀ A₀ B₀ m j ω := by
    funext m ω
    rw [martGamma_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [martDeltaGamma_def, epochOutcomeSL_def]
  rw [heq_proc] at hmart hsub hM2_int hvar
  refine ⟨hmart, hsub, hM2_int, fun {m} hm ↦ ?_⟩
  rw [hvar m]
  have hterm : ∀ k ∈ Finset.range m,
      ∫ ω, (F k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P ≤ Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by
    intro k hk
    have hk_lt : k < τ₀ := lt_trans (Finset.mem_range.mp hk) hm
    obtain ⟨C₂, hC₂⟩ := hbd2 k
    have hnorm : Integrable
        (fun h ↦ ∫ e, ‖(F k h e) ^ 2‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const C₂).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hC₂ h
    rw [cond_oneStep_integral model K T C₀ τ₀ k (fun h e ↦ (F k h e) ^ 2)
      (fun h ↦ (hF_sq k h).1) hnorm]
    calc ∫ h, (∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h))
          ∂(P.map (frestrictLe k))
        ≤ ∫ _h, Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const _) fun h ↦ ?_
          · refine (integrable_const C₂).mono'
              StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
            filter_upwards with h'
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact hC₂ h'
          · simpa [hk_lt] using (hF_sq k h).2.2.2
      _ = Bnd / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  calc ∑ k ∈ Finset.range m, ∫ ω, (F k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range m, Bnd * (1 / (((τ₀ - k : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk ↦ (hterm k hk).trans_eq (by ring)
    _ = Bnd * ∑ k ∈ Finset.range m, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ Bnd * (1 / ((τ₀ - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_one_div hm) (by dsimp only [Bnd]; positivity)
    _ = Bnd / ((τ₀ - m : ℕ) : ℝ) := by ring

lemma driftGamma_integrable_and_moments {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {A₀ B₀ : ℝ} (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀) (j : Fin M) :
    let P := resolveMeasure model K T C₀ τ₀
    (∀ m, Integrable (fun ω ↦ driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) P) ∧
      (∀ m, Integrable (fun ω ↦ (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) P) ∧
      (∀ {m : ℕ}, m < τ₀ →
        ∫ ω, driftGamma model K T C₀ τ₀ A₀ B₀ m j ω ∂P ≤
          12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / ((τ₀ - m : ℕ) : ℝ)) ∧
      (∀ {m : ℕ}, m < τ₀ →
        ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2 ∂P ≤
          800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - m : ℕ) : ℝ) ^ 2) := by
  let P := resolveMeasure model K T C₀ τ₀
  let G : (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ := fun k h e ↦
    if ActivePrefix model K T C₀ τ₀ k h then
      2 * |epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
        (epochXHist model K T C₀ τ₀ k h) (e.assortment, e.purchases) j| *
        (epochLength e.purchases : ℝ) / (((τ₀ - k : ℕ) : ℝ) ^ 2)
    else 0
  have hG_step : ∀ k h,
      Integrable (G k h) (resolveKernel model K T C₀ τ₀ k h) ∧
      Integrable (fun e ↦ (G k h e) ^ 2) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, G k h e ∂(resolveKernel model K T C₀ τ₀ k h) ≤
        (if k < τ₀ then 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / (((τ₀ - k : ℕ) : ℝ) ^ 2) else 0) ∧
      ∫ e, (G k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤
        (if k < τ₀ then 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / (((τ₀ - k : ℕ) : ℝ) ^ 4)
          else 0) := by
    intro k h
    by_cases ha : ActivePrefix model K T C₀ τ₀ k h
    · have hk : k < τ₀ := ha.k_lt_tau0
      have hd_pos : (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < τ₀ - k)
      have hγ := ha.epochGammaHist_nonneg
      set γ := epochGammaHist model T C₀ k h
      set x := epochXHist model K T C₀ τ₀ k h
      have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
      have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
      let C₁ : ℝ := 2 * A₀ * (1 + B₀ * (K : ℝ)) ^ 2 / (((τ₀ - k : ℕ) : ℝ) ^ 2)
      have hsumG1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(2 * |epochResNum model A₀ B₀ K γ x SL j| * (epochLength SL.2 : ℝ) /
            (((τ₀ - k : ℕ) : ℝ) ^ 2))|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK C₁ 2 (by positivity) fun SL ↦ by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
          have h1 := epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL
          have hlen : (epochLength SL.2 : ℝ) = ((SL.2.length + 1 : ℕ) : ℝ) := by
            rw [epochLength_def]; push_cast; ring
          rw [hlen]
          calc 2 * |epochResNum model A₀ B₀ K γ x SL j| * ((SL.2.length + 1 : ℕ) : ℝ) /
                ((τ₀ - k : ℕ) : ℝ) ^ 2
              ≤ 2 * (A₀ * (1 + B₀ * (K : ℝ)) ^ 2 * ((SL.2.length + 1 : ℕ) : ℝ)) *
                  ((SL.2.length + 1 : ℕ) : ℝ) / ((τ₀ - k : ℕ) : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
                    (Nat.cast_nonneg _)) (sq_nonneg _)
            _ = C₁ * ((SL.2.length + 1 : ℕ) : ℝ) ^ 2 := by dsimp only [C₁]; ring
      have hsumG2 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(2 * |epochResNum model A₀ B₀ K γ x SL j| * (epochLength SL.2 : ℝ) /
            (((τ₀ - k : ℕ) : ℝ) ^ 2)) ^ 2|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (C₁ ^ 2) 4 (sq_nonneg _)
          fun SL ↦ by
            rw [abs_of_nonneg (abs_nonneg _), abs_pow,
              show ((SL.2.length + 1 : ℕ) : ℝ) ^ 4 = (((SL.2.length + 1 : ℕ) : ℝ) ^ 2) ^ 2 by
                ring,
              ← mul_pow, abs_of_nonneg (by positivity)]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have h1 := epochResNum_abs_le model hA₀_nn hB₀_nn hA₀ hB₀ hγ hx01 hxK j SL
            have hlen : (epochLength SL.2 : ℝ) = ((SL.2.length + 1 : ℕ) : ℝ) := by
              rw [epochLength_def]; push_cast; ring
            rw [hlen]
            calc 2 * |epochResNum model A₀ B₀ K γ x SL j| * ((SL.2.length + 1 : ℕ) : ℝ) /
                  ((τ₀ - k : ℕ) : ℝ) ^ 2
                ≤ 2 * (A₀ * (1 + B₀ * (K : ℝ)) ^ 2 * ((SL.2.length + 1 : ℕ) : ℝ)) *
                    ((SL.2.length + 1 : ℕ) : ℝ) / ((τ₀ - k : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
                      (Nat.cast_nonneg _)) (sq_nonneg _)
              _ = C₁ * ((SL.2.length + 1 : ℕ) : ℝ) ^ 2 := by dsimp only [C₁]; ring
      have hG_eq_SL : ∀ SL, G k h ⟨SL.1, SL.2⟩ =
          2 * |epochResNum model A₀ B₀ K γ x SL j| * (epochLength SL.2 : ℝ) /
            (((τ₀ - k : ℕ) : ℝ) ^ 2) := fun SL ↦ by
        dsimp only [G]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
      obtain ⟨hInt1, hEq1⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (G k h)
        (hsumG1.congr fun SL ↦ by
          dsimp only [x, γ]; rw [hG_eq_SL, abs_of_nonneg (by positivity)])
      obtain ⟨hInt2, hEq2⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (G k h e) ^ 2) (hsumG2.congr fun SL ↦ by dsimp only [x, γ]; rw [hG_eq_SL])
      set κ := resolveKernel model K T C₀ τ₀ k h
      let Rf : EpochOutcome N → ℝ := fun e ↦
        |epochResNum model A₀ B₀ K γ x (e.assortment, e.purchases) j|
      let Mf : EpochOutcome N → ℝ := fun e ↦ (epochLength e.purchases : ℝ)
      have hR_sum2 := (sampleEpochPMF_expect_epochResNum_sq model K hγ x hx01 hxK
        hA₀_nn hB₀_nn hA₀ hB₀ j).1
      have hR_sum4 := (sampleEpochPMF_expect_epochResNum_pow_four model K hγ x hx01 hxK
        hA₀_nn hB₀_nn hA₀ hB₀ j).1
      have hM_sum2 := (sampleEpochPMF_expect_epochLength_sq model K x hx01 hxK hB₀_nn hB₀).1
      have hM_sum4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          (epochLength SL.2 : ℝ) ^ 4) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
          rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 SL.2.length, one_mul]
      obtain ⟨hR2_int, hR2_eq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (Rf e) ^ 2) (hR_sum2.congr fun ⟨S, L⟩ ↦ by
          dsimp only [Rf, x, γ]; rw [abs_of_nonneg (sq_nonneg _), sq_abs])
      obtain ⟨hR4_int, hR4_eq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (Rf e) ^ 4) (hR_sum4.congr fun ⟨S, L⟩ ↦ by
          dsimp only [Rf, x, γ]
          rw [abs_of_nonneg (by positivity),
            show |epochResNum model A₀ B₀ K γ x (S, L) j| ^ 4 =
              (|epochResNum model A₀ B₀ K γ x (S, L) j| ^ 2) ^ 2 by ring,
            sq_abs]
          ring)
      obtain ⟨hM2_int, hM2_eq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (Mf e) ^ 2) (hM_sum2.congr fun ⟨S, L⟩ ↦ by
          dsimp only [Mf, x]; rw [abs_of_nonneg (sq_nonneg _)])
      obtain ⟨hM4_int, hM4_eq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h
        (fun e ↦ (Mf e) ^ 4) (hM_sum4.congr fun ⟨S, L⟩ ↦ by
          dsimp only [Mf, x]; rw [abs_of_nonneg (by positivity)])
      have hRM_int : Integrable (fun e ↦ Rf e * Mf e) κ := by
        refine (hInt1.const_mul (((τ₀ - k : ℕ) : ℝ) ^ 2 / 2)).congr
          (Filter.Eventually.of_forall fun e ↦ ?_)
        dsimp only [G, Rf, Mf, γ, x]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
        field_simp [hd_pos.ne']
      have hRM2_int : Integrable (fun e ↦ (Rf e) ^ 2 * (Mf e) ^ 2) κ := by
        refine (hInt2.const_mul (((τ₀ - k : ℕ) : ℝ) ^ 4 / 4)).congr
          (Filter.Eventually.of_forall fun e ↦ ?_)
        dsimp only [G, Rf, Mf, γ, x]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
        field_simp [hd_pos.ne']; ring
      have hR2_le : ∫ e, (Rf e) ^ 2 ∂κ ≤ 4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        rw [hR2_eq]
        have h1 := (sampleEpochPMF_expect_epochResNum_sq model K hγ x hx01 hxK
          hA₀_nn hB₀_nn hA₀ hB₀ j).2
        have h1' : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal *
              Rf ⟨SL.1, SL.2⟩ ^ 2) ≤
            2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 := by
          refine le_of_eq_of_le ?_ h1
          exact tsum_congr fun SL ↦ by dsimp only [Rf, x, γ]; rw [sq_abs]
        have hb1 : B₀ * (K : ℝ) ≤ 1 + B₀ * (K : ℝ) := by linarith
        have hb2 : 1 + 2 * B₀ * (K : ℝ) ≤ 2 * (1 + B₀ * (K : ℝ)) := by linarith
        have hmul : 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2 ≤
            4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
          have hnn1 : 0 ≤ 2 * A₀ ^ 2 := by positivity
          have hnn2 : 0 ≤ (1 + B₀ * (K : ℝ)) ^ 2 := by positivity
          have hmul' : B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) ≤ 2 * (1 + B₀ * (K : ℝ)) ^ 2 := by
            nlinarith [mul_le_mul hb1 hb2 (by positivity) (by positivity)]
          calc 2 * A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) * (1 + B₀ * (K : ℝ)) ^ 2
              = (2 * A₀ ^ 2) * (B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ))) *
                  (1 + B₀ * (K : ℝ)) ^ 2 := by ring
            _ ≤ (2 * A₀ ^ 2) * (2 * (1 + B₀ * (K : ℝ)) ^ 2) * (1 + B₀ * (K : ℝ)) ^ 2 := by
                gcongr
            _ = 4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by ring
        exact h1'.trans hmul
      have hM2_le : ∫ e, (Mf e) ^ 2 ∂κ ≤ 9 * (1 + B₀ * (K : ℝ)) ^ 2 := by
        rw [hM2_eq]
        have h2 := (sampleEpochPMF_expect_epochLength_sq model K x hx01 hxK hB₀_nn hB₀).2
        refine le_of_eq_of_le ?_ h2
        exact tsum_congr fun SL ↦ by dsimp only [Mf, x]
      have hR4_le : ∫ e, (Rf e) ^ 4 ∂κ ≤ 1600 * A₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 8 := by
        rw [hR4_eq]
        have h4 := (sampleEpochPMF_expect_epochResNum_pow_four model K hγ x hx01 hxK
          hA₀_nn hB₀_nn hA₀ hB₀ j).2
        refine le_of_eq_of_le ?_ h4
        refine tsum_congr fun ⟨S, L⟩ ↦ ?_
        dsimp only [Rf, x, γ]
        rw [show |epochResNum model A₀ B₀ K γ x (S, L) j| ^ 4 =
            (|epochResNum model A₀ B₀ K γ x (S, L) j| ^ 2) ^ 2 by ring,
          sq_abs]
        ring
      have hM4_le : ∫ e, (Mf e) ^ 4 ∂κ ≤ 25 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        rw [hM4_eq]
        have h4 := sampleEpochPMF_expect_epochLength_pow_four_le model K x hx01 hxK hB₀_nn hB₀
        have h4' : (∑' SL, ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
              (epochXHist_bounds model K T C₀ τ₀ k h)
              (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal *
              Mf ⟨SL.1, SL.2⟩ ^ 4) ≤ 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
          refine le_of_eq_of_le ?_ h4
          exact tsum_congr fun SL ↦ by dsimp only [Mf, x]
        nlinarith [pow_nonneg (show 0 ≤ 1 + B₀ * (K : ℝ) by positivity) 4]
      have hRM_cs := integral_mul_le_sqrt hR2_int hM2_int hRM_int
      have hR_sqrt : Real.sqrt (∫ e, (Rf e) ^ 2 ∂κ) ≤ 2 * A₀ * (1 + B₀ * (K : ℝ)) ^ 2 := by
        refine (Real.sqrt_le_sqrt hR2_le).trans_eq ?_
        rw [show 4 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 =
            (2 * A₀ * (1 + B₀ * (K : ℝ)) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have hM_sqrt : Real.sqrt (∫ e, (Mf e) ^ 2 ∂κ) ≤ 3 * (1 + B₀ * (K : ℝ)) := by
        refine (Real.sqrt_le_sqrt hM2_le).trans_eq ?_
        rw [show 9 * (1 + B₀ * (K : ℝ)) ^ 2 = (3 * (1 + B₀ * (K : ℝ))) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have hRM_le : ∫ e, Rf e * Mf e ∂κ ≤ 6 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 := by
        calc ∫ e, Rf e * Mf e ∂κ
            ≤ Real.sqrt (∫ e, (Rf e) ^ 2 ∂κ) * Real.sqrt (∫ e, (Mf e) ^ 2 ∂κ) := hRM_cs
          _ ≤ (2 * A₀ * (1 + B₀ * (K : ℝ)) ^ 2) * (3 * (1 + B₀ * (K : ℝ))) :=
              mul_le_mul hR_sqrt hM_sqrt (Real.sqrt_nonneg _) (by positivity)
          _ = 6 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 := by ring
      have hRM2_cs := integral_mul_le_sqrt
        (hR4_int.congr (Filter.Eventually.of_forall fun e ↦ by ring) :
          Integrable (fun e ↦ ((Rf e) ^ 2) ^ 2) κ)
        (hM4_int.congr (Filter.Eventually.of_forall fun e ↦ by ring) :
          Integrable (fun e ↦ ((Mf e) ^ 2) ^ 2) κ) hRM2_int
      have hR4_sqrt : Real.sqrt (∫ e, ((Rf e) ^ 2) ^ 2 ∂κ) ≤
          40 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        have h1' : ∫ e, ((Rf e) ^ 2) ^ 2 ∂κ ≤ (40 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) ^ 2 := by
          rw [show (fun e ↦ ((Rf e) ^ 2) ^ 2) = fun e ↦ (Rf e) ^ 4 from funext fun _ ↦ by ring]
          exact hR4_le.trans_eq (by ring)
        exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by positivity))
      have hM4_sqrt : Real.sqrt (∫ e, ((Mf e) ^ 2) ^ 2 ∂κ) ≤ 5 * (1 + B₀ * (K : ℝ)) ^ 2 := by
        have h1' : ∫ e, ((Mf e) ^ 2) ^ 2 ∂κ ≤ (5 * (1 + B₀ * (K : ℝ)) ^ 2) ^ 2 := by
          rw [show (fun e ↦ ((Mf e) ^ 2) ^ 2) = fun e ↦ (Mf e) ^ 4 from funext fun _ ↦ by ring]
          exact hM4_le.trans_eq (by ring)
        exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by positivity))
      have hRM2_le : ∫ e, (Rf e) ^ 2 * (Mf e) ^ 2 ∂κ ≤ 200 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 := by
        calc ∫ e, (Rf e) ^ 2 * (Mf e) ^ 2 ∂κ
            ≤ Real.sqrt (∫ e, ((Rf e) ^ 2) ^ 2 ∂κ) * Real.sqrt (∫ e, ((Mf e) ^ 2) ^ 2 ∂κ) :=
              hRM2_cs
          _ ≤ (40 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 4) * (5 * (1 + B₀ * (K : ℝ)) ^ 2) :=
              mul_le_mul hR4_sqrt hM4_sqrt (Real.sqrt_nonneg _) (by positivity)
          _ = 200 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 := by ring
      have hG1_eq : (fun e ↦ G k h e) = fun e ↦ (2 / ((τ₀ - k : ℕ) : ℝ) ^ 2) * (Rf e * Mf e) := by
        ext e; dsimp only [G, Rf, Mf]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]; ring
      have hG2_eq : (fun e ↦ (G k h e) ^ 2) =
          fun e ↦ (4 / ((τ₀ - k : ℕ) : ℝ) ^ 4) * ((Rf e) ^ 2 * (Mf e) ^ 2) := by
        ext e; dsimp only [G, Rf, Mf]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]; ring
      refine ⟨hInt1, hInt2, ?_, ?_⟩
      · simp only [hk, ↓reduceIte]
        rw [hG1_eq, integral_const_mul]
        calc (2 / ((τ₀ - k : ℕ) : ℝ) ^ 2) * ∫ e, Rf e * Mf e ∂κ
            ≤ (2 / ((τ₀ - k : ℕ) : ℝ) ^ 2) * (6 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left hRM_le (by positivity)
          _ = 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / ((τ₀ - k : ℕ) : ℝ) ^ 2 := by ring
      · simp only [hk, ↓reduceIte]
        rw [hG2_eq, integral_const_mul]
        calc (4 / ((τ₀ - k : ℕ) : ℝ) ^ 4) * ∫ e, (Rf e) ^ 2 * (Mf e) ^ 2 ∂κ
            ≤ (4 / ((τ₀ - k : ℕ) : ℝ) ^ 4) * (200 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6) :=
              mul_le_mul_of_nonneg_left hRM2_le (by positivity)
          _ = 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by ring
    · have hzero : G k h = 0 := by ext e; simp [G, ha]
      refine ⟨by simp [hzero], by simp [hzero], ?_, ?_⟩
      · simp only [hzero, Pi.zero_apply, integral_zero]
        by_cases hk : k < τ₀
        · simp only [hk, ↓reduceIte]; positivity
        · simp [hk]
      · simp only [hzero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero]
        by_cases hk : k < τ₀
        · simp only [hk, ↓reduceIte]; positivity
        · simp [hk]
  have hstep1_int : ∀ k, Integrable (fun ω ↦ G k (frestrictLe k ω) (ω (k + 1))) P := fun k ↦
    cond_oneStep_integrable_of_bound model K T C₀ τ₀ k (G k) (fun h ↦ (hG_step k h).1)
      (if k < τ₀ then 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / (((τ₀ - k : ℕ) : ℝ) ^ 2) else 0)
      fun h ↦ by
        have hnn : ∀ e, 0 ≤ G k h e := fun e ↦ by
          dsimp only [G]; split_ifs <;> [positivity; exact le_rfl]
        simpa only [Real.norm_of_nonneg (hnn _)] using (hG_step k h).2.2.1
  have hstep2_int : ∀ k, Integrable (fun ω ↦ (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) P :=
    fun k ↦ cond_oneStep_integrable_of_bound model K T C₀ τ₀ k (fun h e ↦ (G k h e) ^ 2)
      (fun h ↦ (hG_step k h).2.1)
      (if k < τ₀ then 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / (((τ₀ - k : ℕ) : ℝ) ^ 4) else 0)
      fun h ↦ by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hG_step k h).2.2.2
  have hG_eq : ∀ k ω, driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω =
      G k (frestrictLe k ω) (ω (k + 1)) := fun k ω ↦ by
    rw [driftStepGamma_def, epochOutcomeSL_def]
  have hdrift1 : ∀ m, Integrable (fun ω ↦ driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) P := fun m ↦ by
    induction m with
    | zero => simp [driftGamma_def]
    | succ m ih =>
        refine (ih.add (hstep1_int m)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Pi.add_apply]; rw [driftGamma_succ, hG_eq]
  have hdrift2 : ∀ m, Integrable (fun ω ↦ (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) P :=
    fun m ↦ by
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) P := by
        let g : (Π _ : Iic m, EpochOutcome N) → ℝ := fun h ↦
          (∑ k : Fin m, G k.1
            (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.2.le h)
            (h ⟨k.1 + 1, mem_Iic.mpr k.2⟩)) ^ 2
        have heq : (fun ω ↦ (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2) =
            g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
          funext ω
          dsimp only [g, Function.comp_apply]
          rw [driftGamma_def, ← Fin.sum_univ_eq_sum_range]
          exact congrArg (· ^ 2) (Finset.sum_congr rfl fun k _ ↦ by rw [hG_eq]; rfl)
        rw [heq]
        exact ((stronglyMeasurable_comp_frestrictLe m g).mono
          (Filtration.piLE.le m)).aestronglyMeasurable
      have hsum_int : Integrable (fun ω ↦ (m : ℝ) * ∑ k ∈ Finset.range m,
          (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) P := by
        refine Integrable.const_mul ?_ (m : ℝ)
        clear hmeas
        induction m with
        | zero => simp
        | succ m' ih =>
            refine (ih.add (hstep2_int m')).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
            simp [Finset.sum_range_succ]
      refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), driftGamma_def]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ ↦ (1 : ℝ))
        (fun k ↦ driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω)
      have hcongr : ∑ k ∈ Finset.range m,
            driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω ^ 2 =
          ∑ k ∈ Finset.range m, G k (frestrictLe k ω) (ω (k + 1)) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hG_eq]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        one_mul] at hcs
      exact hcs.trans_eq (by rw [hcongr])
  have hstep1_bd : ∀ k, k < τ₀ →
      ∫ ω, G k (frestrictLe k ω) (ω (k + 1)) ∂P ≤
        12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / (((τ₀ - k : ℕ) : ℝ) ^ 2) := fun k hk ↦ by
    set C₁ := 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / (((τ₀ - k : ℕ) : ℝ) ^ 2)
    have hnorm : Integrable
        (fun h ↦ ∫ e, ‖G k h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const C₁).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      have hnn : 0 ≤ ∫ e, ‖G k h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hge0 : ∀ e, 0 ≤ G k h e := fun e ↦ by
        dsimp only [G]; split_ifs <;> [positivity; exact le_rfl]
      simpa only [Real.norm_of_nonneg (hge0 _), hk, ↓reduceIte] using (hG_step k h).2.2.1
    rw [cond_oneStep_integral model K T C₀ τ₀ k (G k) (fun h ↦ (hG_step k h).1) hnorm]
    calc ∫ h, (∫ e, G k h e ∂(resolveKernel model K T C₀ τ₀ k h)) ∂(P.map (frestrictLe k))
        ≤ ∫ _h, C₁ ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const C₁) fun h ↦ ?_
          · refine (integrable_const C₁).mono'
              StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
            filter_upwards with h'
            rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ by
              dsimp only [G]; split_ifs <;> [positivity; exact le_rfl])]
            simpa [hk] using (hG_step k h').2.2.1
          · simpa [hk] using (hG_step k h).2.2.1
      _ = C₁ := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hstep2_bd : ∀ k, k < τ₀ →
      ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P ≤
        800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / (((τ₀ - k : ℕ) : ℝ) ^ 4) := fun k hk ↦ by
    set C₂ := 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / (((τ₀ - k : ℕ) : ℝ) ^ 4)
    have hnorm : Integrable
        (fun h ↦ ∫ e, ‖(G k h e) ^ 2‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const C₂).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa [Real.norm_of_nonneg (sq_nonneg _), hk] using (hG_step k h).2.2.2
    rw [cond_oneStep_integral model K T C₀ τ₀ k (fun h e ↦ (G k h e) ^ 2)
      (fun h ↦ (hG_step k h).2.1) hnorm]
    calc ∫ h, (∫ e, (G k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h)) ∂(P.map (frestrictLe k))
        ≤ ∫ _h, C₂ ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const C₂) fun h ↦ ?_
          · refine (integrable_const C₂).mono'
              StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
            filter_upwards with h'
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            simpa [hk] using (hG_step k h').2.2.2
          · simpa [hk] using (hG_step k h).2.2.2
      _ = C₂ := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  refine ⟨hdrift1, hdrift2, fun {m} hm ↦ ?_, fun {m} hm ↦ ?_⟩
  · have hsum_int : ∫ ω, driftGamma model K T C₀ τ₀ A₀ B₀ m j ω ∂P =
        ∑ k ∈ Finset.range m, ∫ ω, G k (frestrictLe k ω) (ω (k + 1)) ∂P := by
      induction m with
      | zero => simp [driftGamma_def]
      | succ m' ih =>
          have hid : (fun ω ↦ driftGamma model K T C₀ τ₀ A₀ B₀ (m' + 1) j ω) =
              fun ω ↦ driftGamma model K T C₀ τ₀ A₀ B₀ m' j ω +
                G m' (frestrictLe m' ω) (ω (m' + 1)) := by
            funext ω; rw [driftGamma_succ, hG_eq]
          rw [hid, integral_add (hdrift1 m') (hstep1_int m'), ih (Nat.lt_of_succ_lt hm),
            Finset.sum_range_succ]
    rw [hsum_int]
    calc ∑ k ∈ Finset.range m, ∫ ω, G k (frestrictLe k ω) (ω (k + 1)) ∂P
        ≤ ∑ k ∈ Finset.range m,
            12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 * (1 / (((τ₀ - k : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun k hk ↦
            (hstep1_bd k (lt_trans (Finset.mem_range.mp hk) hm)).trans_eq (by ring)
      _ = 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 *
            ∑ k ∈ Finset.range m, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 * (1 / ((τ₀ - m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_one_div hm) (by positivity)
      _ = 12 * A₀ * (1 + B₀ * (K : ℝ)) ^ 3 / ((τ₀ - m : ℕ) : ℝ) := by ring
  · have hpt_cs : ∀ ω : EpochTraj N,
        (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2 ≤
          (1 / ((τ₀ - m : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range m,
              ((τ₀ - k : ℕ) : ℝ) ^ 2 * (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 := fun ω ↦ by
      have heq_sum : driftGamma model K T C₀ τ₀ A₀ B₀ m j ω =
          ∑ k ∈ Finset.range m,
            (1 / ((τ₀ - k : ℕ) : ℝ)) *
              (((τ₀ - k : ℕ) : ℝ) * G k (frestrictLe k ω) (ω (k + 1))) := by
        rw [driftGamma_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_pos : ((τ₀ - k : ℕ) : ℝ) ≠ 0 := by
          have : 0 < τ₀ - k := by have := Finset.mem_range.mp hk; omega
          exact Nat.cast_ne_zero.mpr this.ne'
        rw [hG_eq, one_div, inv_mul_cancel_left₀ hk_pos]
      rw [heq_sum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
        (fun k ↦ (1 : ℝ) / ((τ₀ - k : ℕ) : ℝ))
        (fun k ↦ ((τ₀ - k : ℕ) : ℝ) * G k (frestrictLe k ω) (ω (k + 1)))
      have h1 : ∑ k ∈ Finset.range m, (1 / ((τ₀ - k : ℕ) : ℝ)) ^ 2 ≤
          1 / ((τ₀ - m : ℕ) : ℝ) := by
        simpa [one_div, inv_pow] using sum_inv_sq_le_one_div hm
      have h2_nn : 0 ≤ ∑ k ∈ Finset.range m,
          (((τ₀ - k : ℕ) : ℝ) * G k (frestrictLe k ω) (ω (k + 1))) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul : (∑ k ∈ Finset.range m, (1 / ((τ₀ - k : ℕ) : ℝ)) ^ 2) *
          (∑ k ∈ Finset.range m,
            (((τ₀ - k : ℕ) : ℝ) * G k (frestrictLe k ω) (ω (k + 1))) ^ 2) ≤
          (1 / ((τ₀ - m : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range m,
              ((τ₀ - k : ℕ) : ℝ) ^ 2 * (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 := by
        refine (mul_le_mul_of_nonneg_right h1 h2_nn).trans_eq ?_
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
      exact hcs.trans hmul
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range m,
        ((τ₀ - k : ℕ) : ℝ) ^ 2 * (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) P := by
      have : ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
          ((τ₀ - k : ℕ) : ℝ) ^ 2 * (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) P := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            refine (ih.add ((hstep2_int n).const_mul (((τ₀ - n : ℕ) : ℝ) ^ 2))).congr
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            simp [Finset.sum_range_succ]
      exact this m
    have hint_rhs : ∫ ω, (1 / ((τ₀ - m : ℕ) : ℝ)) *
        (∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
          (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) ∂P =
        (1 / ((τ₀ - m : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
            ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P := by
      rw [integral_const_mul]; congr 1
      clear hpt_cs
      have hrec : ∀ n : ℕ, ∫ ω, (∑ k ∈ Finset.range n, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
            (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) ∂P =
          ∑ k ∈ Finset.range n, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
            ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            have hadd : (fun ω : EpochTraj N ↦
                  ∑ k ∈ Finset.range (n + 1), ((τ₀ - k : ℕ) : ℝ) ^ 2 *
                    (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) =
                fun ω : EpochTraj N ↦
                  (∑ k ∈ Finset.range n, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
                    (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) +
                    ((τ₀ - n : ℕ) : ℝ) ^ 2 * (G n (frestrictLe n ω) (ω (n + 1))) ^ 2 := by
              funext ω; simp [Finset.sum_range_succ]
            have hintn : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
                (G k (frestrictLe k ω) (ω (k + 1))) ^ 2) P := by
              clear hadd ih
              induction n with
              | zero => simp
              | succ n' ih' =>
                  refine (ih'.add ((hstep2_int n').const_mul (((τ₀ - n' : ℕ) : ℝ) ^ 2))).congr
                    (Filter.Eventually.of_forall fun ω ↦ ?_)
                  simp [Finset.sum_range_succ]
            rw [hadd, integral_add hintn ((hstep2_int n).const_mul _), ih,
              integral_const_mul, Finset.sum_range_succ]
      exact hrec m
    have hint_le : ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2 ∂P ≤
        (1 / ((τ₀ - m : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
            ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P := by
      rw [← hint_rhs]
      exact integral_mono (hdrift2 m) (hsum_int.const_mul _) hpt_cs
    have hsum_le : ∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
          ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P ≤
        800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - m : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
            ∫ ω, (G k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P
          ≤ ∑ k ∈ Finset.range m, ((τ₀ - k : ℕ) : ℝ) ^ 2 *
              (800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / (((τ₀ - k : ℕ) : ℝ) ^ 4)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (hstep2_bd k (lt_trans (Finset.mem_range.mp hk) hm)) (sq_nonneg _)
        _ = 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 *
              ∑ k ∈ Finset.range m, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_pos : ((τ₀ - k : ℕ) : ℝ) ≠ 0 := by
              have : 0 < τ₀ - k := by have := Finset.mem_range.mp hk; omega
              exact Nat.cast_ne_zero.mpr this.ne'
            field_simp [hk_pos]
        _ ≤ 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 * (1 / ((τ₀ - m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_one_div hm) (by positivity)
        _ = 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - m : ℕ) : ℝ) := by ring
    calc ∫ ω, (driftGamma model K T C₀ τ₀ A₀ B₀ m j ω) ^ 2 ∂P
        ≤ (1 / ((τ₀ - m : ℕ) : ℝ)) *
            (800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - m : ℕ) : ℝ)) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = 800 * A₀ ^ 2 * (1 + B₀ * (K : ℝ)) ^ 6 / ((τ₀ - m : ℕ) : ℝ) ^ 2 := by ring

end MartingaleBounds

section TailSupportProfitAndExecution

lemma epochLength_tail_prob_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀)
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    (resolveMeasure model K T C₀ τ₀).real
        {ω : EpochTraj N | ActivePrefix model K T C₀ τ₀ k (frestrictLe k ω) ∧
          (tRem T k ω : ℝ) / 2 < (epochLength (ω (k + 1)).purchases : ℝ)} ≤
      384 * (1 + B₀ * (K : ℝ)) ^ 4 / ((τ₀ - k : ℕ) : ℝ) ^ 4 := by
  set P := resolveMeasure model K T C₀ τ₀
  let F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ := fun h e ↦
    if ActivePrefix model K T C₀ τ₀ k h then (epochLength e.purchases : ℝ) ^ 4 else 0
  have hF_step : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h) ≤ 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    intro h
    by_cases ha : ActivePrefix model K T C₀ τ₀ k h
    · set x := epochXHist model K T C₀ τ₀ k h
      have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
      have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
      have hsum4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          |(epochLength SL.2 : ℝ) ^ 4|) :=
        summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity), epochLength_def,
            Nat.add_comm 1 SL.2.length, one_mul]
      have hF_eq : ∀ SL : Finset (Fin N) × List (Fin N),
          F h ⟨SL.1, SL.2⟩ = (epochLength SL.2 : ℝ) ^ 4 := fun SL ↦ by
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
      obtain ⟨hInt, hEq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F h)
        (hsum4.congr fun SL ↦ by
          dsimp only [x]; rw [hF_eq, abs_of_nonneg (by positivity)])
      refine ⟨hInt, ?_⟩
      rw [hEq]
      simp_rw [hF_eq]
      exact sampleEpochPMF_expect_epochLength_pow_four_le model K x hx01 hxK hB₀_nn hB₀
    · have hz : F h = 0 := by ext e; simp [F, ha]
      refine ⟨by simp [hz], ?_⟩
      simp only [hz, Pi.zero_apply, integral_zero]
      positivity
  have hF_int := cond_oneStep_integrable_of_bound model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1)
    (24 * (1 + B₀ * (K : ℝ)) ^ 4) fun h ↦ by
      have hnn : ∀ e, 0 ≤ F h e := fun e ↦ by dsimp only [F]; split_ifs <;> positivity
      simpa only [Real.norm_of_nonneg (hnn _)] using (hF_step h).2
  have hF_bd : ∫ ω, F (frestrictLe k ω) (ω (k + 1)) ∂P ≤ 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    have hnorm : Integrable (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
        (P.map (frestrictLe k)) := by
      refine (integrable_const (24 * (1 + B₀ * (K : ℝ)) ^ 4)).mono'
        StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      have hnn : 0 ≤ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hnn_e : ∀ e, 0 ≤ F h e := fun e ↦ by dsimp only [F]; split_ifs <;> positivity
      simpa only [Real.norm_of_nonneg (hnn_e _)] using (hF_step h).2
    rw [cond_oneStep_integral model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1) hnorm]
    calc ∫ h, (∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h)) ∂(P.map (frestrictLe k))
        ≤ ∫ _h, 24 * (1 + B₀ * (K : ℝ)) ^ 4 ∂(P.map (frestrictLe k)) := by
          refine integral_mono ?_ (integrable_const _) fun h ↦ (hF_step h).2
          refine (integrable_const (24 * (1 + B₀ * (K : ℝ)) ^ 4)).mono'
            StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
          filter_upwards with h'
          rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ by
            dsimp only [F]; split_ifs <;> positivity)]
          exact (hF_step h').2
      _ = 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
          simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one]
  let A : Set (EpochTraj N) := {ω | ActivePrefix model K T C₀ τ₀ k (frestrictLe k ω) ∧
    (tRem T k ω : ℝ) / 2 < (epochLength (ω (k + 1)).purchases : ℝ)}
  have hA_meas : MeasurableSet A := by
    have heq : A = frestrictLe (k + 1) ⁻¹'
        {h' : Π _ : Iic (k + 1), EpochOutcome N |
          ActivePrefix model K T C₀ τ₀ k
              (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h') ∧
            (tRemHist T k (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ h') : ℝ) / 2 <
              (epochLength (h' ⟨k + 1, mem_Iic.mpr le_rfl⟩).purchases : ℝ)} := by
      have hsub : ∀ ω : EpochTraj N,
          frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
            (frestrictLe (k + 1) ω) = frestrictLe k ω := fun _ ↦ rfl
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, hsub]
      rw [tRem_def]
      rfl
    rw [heq]
    exact (Set.to_countable _).measurableSet.preimage (measurable_frestrictLe (k + 1))
  set c : ℝ := (((τ₀ - k : ℕ) : ℝ) / 2) ^ 4
  have hc_pos : 0 < c := by
    have : 0 < τ₀ - k := by omega
    positivity
  have hind : c * P.real A ≤ ∫ ω, F (frestrictLe k ω) (ω (k + 1)) ∂P := by
    have heq : ∫ ω, A.indicator (fun _ ↦ c) ω ∂P = c * P.real A := by
      rw [integral_indicator_const c hA_meas, smul_eq_mul, mul_comm]
    rw [← heq]
    refine integral_mono ((integrable_const c).indicator hA_meas) hF_int fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hω.1 hn)]
      have ht_ge : ((τ₀ - k : ℕ) : ℝ) ≤ (tRem T k ω : ℝ) := by
        rw [tRem_def]; exact hω.1.tRemHist_ge_real
      have hle : ((τ₀ - k : ℕ) : ℝ) / 2 ≤ (epochLength (ω (k + 1)).purchases : ℝ) := by
        linarith [hω.2]
      exact pow_le_pow_left₀ (by positivity) hle 4
    · rw [Set.indicator_of_notMem hω]
      dsimp only [F]; split_ifs <;> positivity
  have hdiv := (div_le_div_of_nonneg_right (hind.trans hF_bd) hc_pos.le)
  rw [mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
  exact hdiv.trans_eq (by dsimp only [c]; ring)

lemma epochSupport_prob_zero {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀) :
    (resolveMeasure model K T C₀ τ₀).real
        {ω : EpochTraj N | ¬((ω (k + 1)).assortment.card ≤ K ∧
          ∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment)} = 0 := by
  set P := resolveMeasure model K T C₀ τ₀
  let B : Set (EpochTraj N) := {ω | ¬((ω (k + 1)).assortment.card ≤ K ∧
    ∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment)}
  have hB_meas : MeasurableSet B := by
    have heq : B = (fun ω : EpochTraj N ↦ ω (k + 1)) ⁻¹'
        {e : EpochOutcome N | ¬(e.assortment.card ≤ K ∧ ∀ i ∈ e.purchases, i ∈ e.assortment)} := rfl
    rw [heq]
    exact (Set.to_countable _).measurableSet.preimage (measurable_pi_apply (k + 1))
  let F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ := fun _ e ↦
    if (e.assortment.card ≤ K ∧ ∀ i ∈ e.purchases, i ∈ e.assortment) then 0 else 1
  have hF_step : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0 := fun h ↦ by
    set x := epochXHist model K T C₀ τ₀ k h
    have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
    have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
    have hsum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        |if (SL.1.card ≤ K ∧ ∀ i ∈ SL.2, i ∈ SL.1) then (0 : ℝ) else 1|) :=
      summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 0 zero_le_one fun SL ↦ by
        rw [pow_zero, mul_one]; split_ifs <;> norm_num
    obtain ⟨hInt, hEq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F h) hsum
    refine ⟨hInt, ?_⟩
    rw [hEq]
    have hzero : (fun SL : Finset (Fin N) × List (Fin N) ↦
        ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
          (epochXHist_bounds model K T C₀ τ₀ k h)
          (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * F h ⟨SL.1, SL.2⟩) =
        fun _ ↦ 0 := by
      funext SL
      by_cases hp : (sampleEpochPMF model K x hx01 hxK) SL = 0
      · dsimp only [x] at hp; simp [hp]
      · have hsupp := sampleEpochPMF_support model K x hx01 hxK ((PMF.mem_support_iff _ _).mpr hp)
        dsimp only [F]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hsupp hn), mul_zero]
    rw [hzero, tsum_zero]
  have hnorm : Integrable (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      (P.map (frestrictLe k)) := by
    refine (integrable_const (1 : ℝ)).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with h
    have hle1 : ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤
        ∫ _e : EpochOutcome N, (1 : ℝ) ∂(resolveKernel model K T C₀ τ₀ k h) := by
      refine integral_mono (hF_step h).1.norm (integrable_const 1) fun e ↦ ?_
      dsimp only [F]; split_ifs <;> norm_num
    have hnn : 0 ≤ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hle1.trans_eq (by
      simp [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one])
  have hint0 : ∫ ω, F (frestrictLe k ω) (ω (k + 1)) ∂P = 0 := by
    rw [cond_oneStep_integral model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1) hnorm]
    simp_rw [(hF_step _).2]; simp
  have heq_ind : (fun ω : EpochTraj N ↦ F (frestrictLe k ω) (ω (k + 1))) =
      B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    dsimp only [B, F]
    by_cases hP : (ω (k + 1)).assortment.card ≤ K ∧
        ∀ i ∈ (ω (k + 1)).purchases, i ∈ (ω (k + 1)).assortment
    · rw [Set.indicator_of_notMem (by simpa [B] using hP),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn)]
    · rw [Set.indicator_of_mem (by simpa [B] using hP)]; simp only [hP, ↓reduceIte]
  rw [heq_ind, integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one] at hint0
  exact hint0

lemma epochProfit_integrable_and_condExp {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀)
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    let P := resolveMeasure model K T C₀ τ₀
    Integrable (fun ω ↦ epochProfit model (ω (k + 1)).purchases) P ∧
      P[fun ω ↦ epochProfit model (ω (k + 1)).purchases | Filtration.piLE k] =ᵐ[P]
        fun ω ↦ psiObj model (epochX model K T C₀ τ₀ k ω) := by
  set P := resolveMeasure model K T C₀ τ₀
  let F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ :=
    fun _ e ↦ epochProfit model e.purchases
  have hF_step : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤ 1 + B₀ * (K : ℝ) ∧
      ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h) =
        psiObj model (epochXHist model K T C₀ τ₀ k h) := fun h ↦ by
    set x := epochXHist model K T C₀ τ₀ k h
    have hx01 := epochXHist_bounds model K T C₀ τ₀ k h
    have hxK := epochXHist_sum_le model K T C₀ τ₀ k h
    have hsum1 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        |epochProfit model SL.2|) :=
      summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 1 zero_le_one fun SL ↦ by
        rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (epochProfit_nonneg model SL.2),
          pow_one, one_mul, epochProfit_def]
        have hr : (SL.2.map model.r).sum ≤ (SL.2.length : ℝ) := by
          induction SL.2 with
          | nil => simp
          | cons a L ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one]
              linarith [model.r_le_one a]
        have hlen : (SL.2.length : ℝ) ≤ ((SL.2.length + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ SL.2.length
        exact hr.trans hlen
    obtain ⟨hInt, hEq⟩ := resolveKernel_integral_eq_tsum model K T C₀ hk h (F h) hsum1
    have hEq_psi : ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h) = psiObj model x := by
      rw [hEq]
      exact (lem_delta_centered model K x hx01 hxK).2.2.2
    have hnorm_eq : (fun e ↦ ‖F h e‖) = F h := by
      ext e
      exact Real.norm_of_nonneg (epochProfit_nonneg model e.purchases)
    have hpsi_le : psiObj model x ≤ 1 + B₀ * (K : ℝ) := by
      rw [psiObj_def]
      have hsum : ∑ i : Fin N, model.r i * model.v i * x i ≤ B₀ * (K : ℝ) := by
        calc ∑ i : Fin N, model.r i * model.v i * x i
            ≤ ∑ i : Fin N, B₀ * x i := Finset.sum_le_sum fun i _ ↦ by
              have hr1 : model.r i * model.v i ≤ B₀ := by
                have := mul_le_of_le_one_left (model.v_pos i).le (model.r_le_one i)
                linarith [hB₀ i]
              exact mul_le_mul_of_nonneg_right hr1 (hx01 i).1
          _ = B₀ * ∑ i : Fin N, x i := by rw [← Finset.mul_sum]
          _ ≤ B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK hB₀_nn
      linarith
    refine ⟨hInt, ?_, hEq_psi⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall fun e ↦ congrFun hnorm_eq e), hEq_psi]
    exact hpsi_le
  have hnorm : Integrable (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      (P.map (frestrictLe k)) := by
    refine (integrable_const (1 + B₀ * (K : ℝ))).mono'
      StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hF_step h).2.1
  refine ⟨cond_oneStep_integrable_of_bound model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1)
    (1 + B₀ * (K : ℝ)) (fun h ↦ (hF_step h).2.1), ?_⟩
  filter_upwards [condExp_oneStep model K T C₀ τ₀ k F (fun h ↦ (hF_step h).1) hnorm] with ω hω
  rw [hω, (hF_step (frestrictLe k ω)).2.2, epochX_def]

end TailSupportProfitAndExecution

end

end Papers.arxiv_2407_05564

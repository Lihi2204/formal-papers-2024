module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15589.MaximalMoment

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Probability.Moments.SubGaussian
import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Rademacher--Menshov Convergence, Tail Supremum Bounds, and Hoeffding's Inequality

This module formalizes Sections 2.4 and 2.5 of `arXiv:2408.15589v3`
(`sign_changes_III_revision.tex`): the Rademacher--Menshov almost-sure convergence theorem for
weighted sums of Rademacher random multiplicative functions, Lemma 2.1 for tail suprema (both for
`tsum` tails and for almost-sure partial-sum limits), prime reciprocal square series bounds, and
Hoeffding's sub-Gaussian tail inequality (Lemma 2.2) for prime random Dirichlet series.

## Main declarations

- `Papers.arxiv_2408_15589.rademacher_menshov_ae_tendsto`: Rademacher--Menshov almost-sure
  convergence of partial sums `\sum_{n < N} a(n) f(n)`.
- `Papers.arxiv_2408_15589.lemma_maximal_inequality`,
  `Papers.arxiv_2408_15589.lemma_maximal_inequality_of_three_le`,
  `Papers.arxiv_2408_15589.lemma_maximal_inequality_rpow`,
  `Papers.arxiv_2408_15589.lemma_maximal_inequality_rpow_of_three_le`, and
  `Papers.arxiv_2408_15589.lemma_maximal_inequality_rpow_of_three_le_tendsto`: tail supremum
  probability bounds (Lemma 2.1).
- `Papers.arxiv_2408_15589.prime_rpow_two_mul_summable`,
  `Papers.arxiv_2408_15589.prime_rpow_two_mul_tsum_le`,
  `Papers.arxiv_2408_15589.primeDirichletSeries_ae_tendsto`,
  `Papers.arxiv_2408_15589.lemma_hoeffding`,
  `Papers.arxiv_2408_15589.lemma_hoeffding_neg`, and
  `Papers.arxiv_2408_15589.lemma_hoeffding_abs_tendsto`: prime reciprocal square series bounds,
  a.s. convergence, and Hoeffding's tail inequality (Lemma 2.2).

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 2.4 (`The combination`,
  Lemma 2.1) and Section 2.5 (`Hoeffding's inequality`, Lemma 2.2 and Eq. (2)).

## Implementation notes

- When `\sigma \in (1/2, 1)`, the series `\sum_n \mu(n)^2 n^{-\sigma}` and `\sum_p p^{-\sigma}`
  diverge in absolute value (so Mathlib's unconditional `tsum` totalizes to `0`). Accordingly,
  `lemma_maximal_inequality_rpow_of_three_le_tendsto`, `lemma_hoeffding`, `lemma_hoeffding_neg`,
  and `lemma_hoeffding_abs_tendsto` are stated directly for the non-degenerate almost-sure limits
  of ordered partial sums (`Filter.Tendsto`).
-/

@[expose] public section

namespace Papers.arxiv_2408_15589

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology

section RademacherMenshovAndLemma21

private lemma sum_Ico_add (g : ℕ → ℝ) (a k : ℕ) :
    ∑ r ∈ Finset.Ico a (a + k), g r = ∑ r ∈ Finset.range k, g (a + r) := by
  have h_ico : Finset.Ico a (a + k) =
      (Finset.range k).map ⟨fun r => a + r, add_right_injective a⟩ := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨x - a, by omega, by change a + (x - a) = x; omega⟩,
      fun ⟨r, hr, hrx⟩ => by change a + r = x at hrx; omega⟩
  rw [h_ico, Finset.sum_map]; rfl

private lemma sum_Ico_shift (g : ℕ → ℝ) (a i j : ℕ) :
    ∑ r ∈ Finset.Ico (a + i) (a + j), g r = ∑ r ∈ Finset.Ico i j, g (a + r) := by
  have h_ico : Finset.Ico (a + i) (a + j) =
      (Finset.Ico i j).map ⟨fun r => a + r, add_right_injective a⟩ := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_map]
    exact ⟨fun ⟨h1, h2⟩ => ⟨x - a, ⟨by omega, by omega⟩, by change a + (x - a) = x; omega⟩,
      fun ⟨r, ⟨hr1, hr2⟩, hrx⟩ => by change a + r = x at hrx; omega⟩
  rw [h_ico, Finset.sum_map]; rfl

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω => ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum_rademacher_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) (I : Finset ℕ) :
    ∫ ω, (∑ k ∈ I, a k * f k ω) ^ 2 ∂μ ≤ ∑ k ∈ I, a k ^ 2 := by
  have hsq_eq : ∀ ω, (∑ k ∈ I, a k * f k ω) ^ 2 =
      ∑ j ∈ I, ∑ k ∈ I, (a j * a k) * (f j ω * f k ω) := fun ω => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hint_jk : ∀ j k, Integrable (fun ω => (a j * a k) * (f j ω * f k ω)) μ := fun j k => by
    have hmul : Integrable (fun ω => f j ω * f k ω) μ :=
      (hf.integrable k).mul_of_top_right
        (memLp_top_of_bound (hf.measurable j).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            simpa [Real.norm_eq_abs] using hf.abs_le_one j ω))
    exact hmul.const_mul (a j * a k)
  simp_rw [hsq_eq]
  rw [integral_finset_sum' I fun j _ => integrable_finset_sum' I fun k _ => hint_jk j k]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_finset_sum' I fun k _ => hint_jk j k]
  simp_rw [integral_const_mul, hf.integral_mul]
  rw [Finset.sum_eq_single j]
  · by_cases hsq : Squarefree j <;> simp [hsq] <;> nlinarith
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hnot; exact absurd hj hnot

private lemma integrable_sum_Ico_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) (A B : ℕ) :
    Integrable (fun ω => (∑ k ∈ Finset.Ico A B, a k * f k ω) ^ 2) μ := by
  have hm : Measurable (fun ω => (∑ k ∈ Finset.Ico A B, a k * f k ω) ^ 2) :=
    (Finset.measurable_sum _ fun k _ => (hf.measurable k).const_mul _).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((∑ k ∈ Finset.Ico A B, |a k|) ^ 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (Finset.sum_nonneg (f := fun k => |a k|) fun _ _ => abs_nonneg _), abs_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  nlinarith [abs_nonneg (a k), hf.abs_le_one k ω]

private noncomputable def dyadicSumSq {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, M => fun ω => (∑ k ∈ Finset.Ico M (M + 1), a k * f k ω) ^ 2
  | L + 1, M => fun ω => (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω) ^ 2 +
      dyadicSumSq f a L M ω + dyadicSumSq f a L (M + 2 ^ L) ω

private lemma dyadicSumSq_nonneg {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    ∀ L M ω, 0 ≤ dyadicSumSq f a L M ω
  | 0, _, _ => sq_nonneg _
  | L + 1, M, ω => add_nonneg (add_nonneg (sq_nonneg _) (dyadicSumSq_nonneg f a L M ω))
      (dyadicSumSq_nonneg f a L (M + 2 ^ L) ω)

private lemma dyadicSumSq_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) : ∀ L M, Measurable (dyadicSumSq f a L M)
  | 0, _ => (Finset.measurable_sum _ fun k _ => (hf.measurable k).const_mul _).pow_const 2
  | L + 1, M =>
      (((Finset.measurable_sum _ fun k _ => (hf.measurable k).const_mul _).pow_const 2).add
        (dyadicSumSq_measurable hf a L M)).add (dyadicSumSq_measurable hf a L (M + 2 ^ L))

private lemma dyadicSumSq_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) :
    ∀ L M, Integrable (dyadicSumSq f a L M) μ
  | 0, M => integrable_sum_Ico_sq hf a M (M + 1)
  | L + 1, M => ((integrable_sum_Ico_sq hf a M (M + 2 ^ (L + 1))).add
      (dyadicSumSq_integrable hf a L M)).add (dyadicSumSq_integrable hf a L (M + 2 ^ L))

private lemma integral_dyadicSumSq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) :
    ∀ L M, ∫ ω, dyadicSumSq f a L M ω ∂μ ≤ ((L : ℝ) + 1) * ∑ k ∈ Finset.Ico M (M + 2 ^ L), a k ^ 2
  | 0, M => by
    simp only [dyadicSumSq, Nat.cast_zero, zero_add, one_mul, pow_zero]
    exact integral_sum_rademacher_sq hf a _
  | L + 1, M => by
    have h_int1 := (integrable_sum_Ico_sq hf a M (M + 2 ^ (L + 1))).add
      (dyadicSumSq_integrable hf a L M)
    have h_int2 := dyadicSumSq_integrable hf a L (M + 2 ^ L)
    have h_eq : ∫ ω, dyadicSumSq f a (L + 1) M ω ∂μ =
        (∫ ω, (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω) ^ 2 ∂μ) +
        (∫ ω, dyadicSumSq f a L M ω ∂μ) + (∫ ω, dyadicSumSq f a L (M + 2 ^ L) ω ∂μ) := by
      change ∫ ω, (((fun ω => (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω) ^ 2) +
        dyadicSumSq f a L M) ω + dyadicSumSq f a L (M + 2 ^ L) ω) ∂μ = _
      rw [integral_add h_int1 h_int2]; simp only [Pi.add_apply]
      rw [integral_add (integrable_sum_Ico_sq hf a M (M + 2 ^ (L + 1)))
        (dyadicSumSq_integrable hf a L M)]
    have hsplit : ∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k ^ 2 =
        (∑ k ∈ Finset.Ico M (M + 2 ^ L), a k ^ 2) +
        (∑ k ∈ Finset.Ico (M + 2 ^ L) (M + 2 ^ L + 2 ^ L), a k ^ 2) := by
      rw [show M + 2 ^ (L + 1) = M + 2 ^ L + 2 ^ L by rw [pow_succ]; ring,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right M (2 ^ L))
          (Nat.le_add_right (M + 2 ^ L) (2 ^ L)),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h0 := integral_sum_rademacher_sq hf a (Finset.Ico M (M + 2 ^ (L + 1)))
    have h1 := integral_dyadicSumSq_le hf a L M
    have h2 := integral_dyadicSumSq_le hf a L (M + 2 ^ L)
    rw [h_eq, hsplit]; push_cast; linarith

private lemma partial_sum_sq_le_dyadicSumSq {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    ∀ (L M r : ℕ) (ω : Ω), r ≤ 2 ^ L →
      (∑ k ∈ Finset.Ico M (M + r), a k * f k ω) ^ 2 ≤ ((L : ℝ) + 1) * dyadicSumSq f a L M ω
  | 0, M, r, ω, hr => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hr) with rfl | rfl
    · simp only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_pow (show (2 : ℕ) ≠ 0 by decide),
        Nat.cast_zero, zero_add, one_mul]
      exact dyadicSumSq_nonneg f a 0 M ω
    · simp [dyadicSumSq]
  | L + 1, M, r, ω, hr => by
    have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    by_cases hr_top : r = 2 ^ (L + 1)
    · subst hr_top
      have hle1 : (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω) ^ 2 ≤
          dyadicSumSq f a (L + 1) M ω := by
        simp only [dyadicSumSq]
        linarith [dyadicSumSq_nonneg f a L M ω, dyadicSumSq_nonneg f a L (M + 2 ^ L) ω]
      have hge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) L]
      nlinarith [dyadicSumSq_nonneg f a (L + 1) M ω]
    · rcases le_or_gt r (2 ^ L) with hr_lo | hr_hi
      · refine (partial_sum_sq_le_dyadicSumSq f a L M r ω hr_lo).trans ?_
        simp only [dyadicSumSq]
        push_cast
        nlinarith [sq_nonneg (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω),
          dyadicSumSq_nonneg f a L M ω, dyadicSumSq_nonneg f a L (M + 2 ^ L) ω]
      · have hr'_le : r - 2 ^ L ≤ 2 ^ L := by
          rw [pow_succ'] at hr
          omega
        have hsplit : ∑ k ∈ Finset.Ico M (M + r), a k * f k ω =
            (∑ k ∈ Finset.Ico M (M + 2 ^ L), a k * f k ω) +
            (∑ k ∈ Finset.Ico (M + 2 ^ L) (M + 2 ^ L + (r - 2 ^ L)), a k * f k ω) := by
          rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
            Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right M (2 ^ L))
              (Nat.le_add_right (M + 2 ^ L) (r - 2 ^ L)),
            show M + 2 ^ L + (r - 2 ^ L) = M + r by omega]
        set u : ℝ := ∑ k ∈ Finset.Ico M (M + 2 ^ L), a k * f k ω
        set v : ℝ := ∑ k ∈ Finset.Ico (M + 2 ^ L) (M + 2 ^ L + (r - 2 ^ L)), a k * f k ω
        have hu_le : u ^ 2 ≤ dyadicSumSq f a L M ω := by
          have h := partial_sum_sq_le_dyadicSumSq f a L M (2 ^ L) ω le_rfl
          cases L with
          | zero =>
            simp only [u, pow_zero, dyadicSumSq, Nat.cast_zero, zero_add, one_mul] at h ⊢
            exact h
          | succ L' =>
            simp only [u, dyadicSumSq]
            linarith [dyadicSumSq_nonneg f a L' M ω, dyadicSumSq_nonneg f a L' (M + 2 ^ L') ω]
        have hv_le : v ^ 2 ≤ ((L : ℝ) + 1) * dyadicSumSq f a L (M + 2 ^ L) ω :=
          partial_sum_sq_le_dyadicSumSq f a L (M + 2 ^ L) (r - 2 ^ L) ω hr'_le
        have hcs : (u + v) ^ 2 ≤ ((L : ℝ) + 2) * (u ^ 2 + v ^ 2 / ((L : ℝ) + 1)) := by
          have hsq : 0 ≤ (((L : ℝ) + 1) * u - v) ^ 2 := sq_nonneg _
          have hdiv : (((L : ℝ) + 2) * (u ^ 2 + v ^ 2 / ((L : ℝ) + 1)) - (u + v) ^ 2) *
              ((L : ℝ) + 1) = (((L : ℝ) + 1) * u - v) ^ 2 := by
            field_simp [hL_pos.ne']
            ring
          have hsub := nonneg_of_mul_nonneg_left
            (show 0 ≤ (((L : ℝ) + 2) * (u ^ 2 + v ^ 2 / ((L : ℝ) + 1)) - (u + v) ^ 2) *
              ((L : ℝ) + 1) by linarith) hL_pos
          linarith
        have hv_div : v ^ 2 / ((L : ℝ) + 1) ≤ dyadicSumSq f a L (M + 2 ^ L) ω := by
          rwa [div_le_iff₀ hL_pos, mul_comm]
        rw [hsplit]
        calc (u + v) ^ 2 ≤ ((L : ℝ) + 2) * (u ^ 2 + v ^ 2 / ((L : ℝ) + 1)) := hcs
          _ ≤ ((L : ℝ) + 2) * (dyadicSumSq f a L M ω + dyadicSumSq f a L (M + 2 ^ L) ω) :=
              mul_le_mul_of_nonneg_left (add_le_add hu_le hv_div) (by linarith)
          _ ≤ (((L + 1 : ℕ) : ℝ) + 1) * dyadicSumSq f a (L + 1) M ω := by
              simp only [dyadicSumSq]
              push_cast
              nlinarith [sq_nonneg (∑ k ∈ Finset.Ico M (M + 2 ^ (L + 1)), a k * f k ω)]

private noncomputable def dyadicBlockSup {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (L M : ℕ) (ω : Ω) : ℝ :=
  Finset.sup' (Finset.Iic (2 ^ L)) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
    (fun r => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|)

private lemma dyadicBlockSup_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ) (L M : ℕ) :
    Measurable (dyadicBlockSup f a L M) := by
  have hm : Measurable ((Finset.Iic (2 ^ L)).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
      fun r ω => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|) :=
    Finset.measurable_sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ fun r _ =>
      continuous_abs.measurable.comp
        (Finset.measurable_sum (Finset.Ico M (M + r)) fun k _ => (hf.measurable k).const_mul _)
  convert hm using 1; ext ω; dsimp only [dyadicBlockSup]
  refine le_antisymm
    (Finset.sup'_le (α := ℝ) _ _ fun r hr =>
      Finset.le_sup' (f := fun r ω => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|) hr ω)
    (Finset.sup'_induction (p := fun h : Ω → ℝ => h ω ≤ _) _ _ (fun _ ha _ hb => sup_le ha hb)
      fun r hr => Finset.le_sup' (f := fun r => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|) hr)

private lemma dyadicBlockSup_nonneg {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) (L M : ℕ) (ω : Ω) :
    0 ≤ dyadicBlockSup f a L M ω :=
  le_trans (abs_nonneg _) (Finset.le_sup'
    (f := fun r => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|)
    (Finset.mem_Iic.mpr (Nat.zero_le _)))

private lemma dyadicBlockSup_sq_le {Ω : Type*} (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) (L M : ℕ) (ω : Ω) :
    dyadicBlockSup f a L M ω ^ 2 ≤ ((L : ℝ) + 1) * dyadicSumSq f a L M ω := by
  obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup'
    (⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ : (Finset.Iic (2 ^ L)).Nonempty)
    (fun r => |∑ k ∈ Finset.Ico M (M + r), a k * f k ω|)
  rw [dyadicBlockSup, hsup, sq_abs]
  exact partial_sum_sq_le_dyadicSumSq f a L M r ω (Finset.mem_Iic.mp hr)

private lemma summable_dyadic_weighted_sq {a : ℕ → ℝ}
    (ha_summ : Summable (fun n : ℕ => a n ^ 2 * (Real.log n) ^ 2)) :
    Summable (fun L : ℕ =>
      ((L + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2) := by
  have hnonneg : ∀ L : ℕ, 0 ≤ ((L + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 :=
    fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hL_ge2 : ∀ L : ℕ, 2 ≤ L →
      ((L + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 ≤
        16 * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 * (Real.log k) ^ 2 := by
    intro L hL
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk4 : 4 ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hL) hk.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hk4)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
    have hlogk : (L : ℝ) * (1 / 2) ≤ Real.log (k : ℝ) := by
      calc (L : ℝ) * (1 / 2) ≤ (L : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg L)
        _ = Real.log ((2 : ℝ) ^ L) := (Real.log_pow 2 L).symm
        _ ≤ Real.log (k : ℝ) := Real.log_le_log h2L_pos (by exact_mod_cast hk.1)
    have hL_cast : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hsq_le : ((L + 1 : ℝ) ^ 2) ≤ 16 * (Real.log (k : ℝ)) ^ 2 := by nlinarith
    calc ((L + 1 : ℝ) ^ 2) * a k ^ 2 = a k ^ 2 * ((L + 1 : ℝ) ^ 2) := by ring
      _ ≤ a k ^ 2 * (16 * (Real.log (k : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = 16 * (a k ^ 2 * (Real.log (k : ℝ)) ^ 2) := by ring
  let C : ℝ := (((0 : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.Ico (2 ^ 0) (2 ^ (0 + 1)), a k ^ 2) +
    (((1 : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.Ico (2 ^ 1) (2 ^ (1 + 1)), a k ^ 2) +
    16 * ∑' n : ℕ, a n ^ 2 * (Real.log n) ^ 2
  have h01 : 0 ≤ ∑ k ∈ Finset.Ico (2 ^ 0) (2 ^ (0 + 1)), a k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h24 : 0 ≤ ∑ k ∈ Finset.Ico (2 ^ 1) (2 ^ (1 + 1)), a k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hts_nn : 0 ≤ 16 * ∑' n : ℕ, a n ^ 2 * (Real.log n) ^ 2 :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine summable_of_sum_range_le (c := C) hnonneg fun N => ?_
  rcases le_or_gt N 2 with hN2 | hN2
  · interval_cases N
    · simp only [Finset.sum_range_zero, C]; linarith
    · simp only [Finset.sum_range_one, C, Nat.cast_zero]; linarith
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp only [C]; push_cast; linarith
  · rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 2) hN2.le,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ hx1 hx2 => by
        simp only [Finset.mem_Ico] at hx1 hx2; omega)]
    have htail_le : ∑ L ∈ Finset.Ico 2 N,
        ((L + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 ≤
        16 * ∑' n : ℕ, a n ^ 2 * (Real.log n) ^ 2 := by
      refine (Finset.sum_le_sum fun L hL => hL_ge2 L (Finset.mem_Ico.mp hL).1).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hbi : ∑ L ∈ Finset.Ico 2 N,
          ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 * (Real.log k) ^ 2 =
          ∑ k ∈ (Finset.Ico 2 N).biUnion (fun L => Finset.Ico (2 ^ L) (2 ^ (L + 1))),
            a k ^ 2 * (Real.log k) ^ 2 := by
        symm
        refine Finset.sum_biUnion fun L₁ _ L₂ _ hne => ?_
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_Ico]
        intro _ hx1 hx2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt); omega
        · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt); omega
      rw [hbi]
      exact ha_summ.sum_le_tsum _ (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [C]; push_cast; linarith

/-- Rademacher--Menshov almost-sure convergence (`sign_changes_III_revision.tex` Section 2.4): if
`\sum_{n=1}^\infty a(n)^2 (\log n)^2 < \infty`, then the partial sums `\sum_{n < N} a(n) f(n)`
converge almost surely as `N \to \infty`. -/
theorem rademacher_menshov_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ)
    (ha_summ : Summable (fun n : ℕ => a n ^ 2 * (Real.log n) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n * f n ω) atTop (𝓝 L) := by
  have hD_int : ∀ L : ℕ, Integrable (fun ω => dyadicBlockSup f a L (2 ^ L) ω ^ 2) μ := fun L => by
    refine Integrable.of_bound
      ((dyadicBlockSup_measurable hf a L (2 ^ L)).pow_const 2).aestronglyMeasurable
      ((∑ k ∈ Finset.Ico (2 ^ L) (2 ^ L + 2 ^ L), |a k|) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine sq_le_sq.mpr ?_
    rw [abs_abs, abs_of_nonneg (Finset.sum_nonneg (f := fun k => |a k|) fun _ _ => abs_nonneg _)]
    refine (abs_of_nonneg (dyadicBlockSup_nonneg f a L (2 ^ L) ω)).trans_le
      (Finset.sup'_le (α := ℝ) _ _ fun r hr => ?_)
    rw [Finset.mem_Iic] at hr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun _ _ _ => abs_nonneg _))
    rw [abs_mul]; nlinarith [abs_nonneg (a k), hf.abs_le_one k ω]
  have hw_summ := summable_dyadic_weighted_sq ha_summ
  have hD_sum_int : Summable (fun L : ℕ => ∫ ω, dyadicBlockSup f a L (2 ^ L) ω ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun L => ?_) hw_summ
    calc ∫ ω, dyadicBlockSup f a L (2 ^ L) ω ^ 2 ∂μ
        ≤ ∫ ω, ((L : ℝ) + 1) * dyadicSumSq f a L (2 ^ L) ω ∂μ :=
          integral_mono (hD_int L) ((dyadicSumSq_integrable hf a L (2 ^ L)).const_mul _)
            (dyadicBlockSup_sq_le f a L (2 ^ L))
      _ = ((L : ℝ) + 1) * ∫ ω, dyadicSumSq f a L (2 ^ L) ω ∂μ := integral_const_mul _ _
      _ ≤ ((L : ℝ) + 1) * (((L : ℝ) + 1) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ L + 2 ^ L), a k ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_dyadicSumSq_le hf a L (2 ^ L))
            (by linarith [Nat.cast_nonneg (α := ℝ) L])
      _ = ((L + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k ^ 2 := by
          rw [show 2 ^ L + 2 ^ L = 2 ^ (L + 1) by rw [pow_succ]; ring]; ring
  have hstep_int : ∀ L : ℕ, Integrable (fun ω => ((L + 1 : ℝ) ^ 2) *
      (∑ n ∈ Finset.range (2 ^ (L + 1)), a n * f n ω -
        ∑ n ∈ Finset.range (2 ^ L), a n * f n ω) ^ 2) μ := fun L => by
    have hdiff : ∀ ω, ∑ n ∈ Finset.range (2 ^ (L + 1)), a n * f n ω -
        ∑ n ∈ Finset.range (2 ^ L), a n * f n ω =
        ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k * f k ω := fun ω =>
      (Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))).symm
    simp_rw [hdiff]; exact (integrable_sum_Ico_sq hf a (2 ^ L) (2 ^ (L + 1))).const_mul _
  have hstep_sum_int : Summable (fun L : ℕ => ∫ ω, ((L + 1 : ℝ) ^ 2) *
      (∑ n ∈ Finset.range (2 ^ (L + 1)), a n * f n ω -
        ∑ n ∈ Finset.range (2 ^ L), a n * f n ω) ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => by positivity)
      (fun L => ?_) hw_summ
    have hdiff : ∀ ω, ∑ n ∈ Finset.range (2 ^ (L + 1)), a n * f n ω -
        ∑ n ∈ Finset.range (2 ^ L), a n * f n ω =
        ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a k * f k ω := fun ω =>
      (Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))).symm
    simp_rw [hdiff, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sum_rademacher_sq hf a _) (sq_nonneg _)
  have hae_D := ae_summable_of_nonneg_of_summable_integral hD_int
    (fun _ => Filter.Eventually.of_forall fun _ => sq_nonneg _) hD_sum_int
  have hae_step := ae_summable_of_nonneg_of_summable_integral hstep_int
    (fun _ => Filter.Eventually.of_forall fun _ => by positivity) hstep_sum_int
  have h_inv_summ : Summable (fun L : ℕ => ((L + 1 : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)).comp_injective
      (add_left_injective 1)).congr fun L => by simp [Function.comp_apply]
  refine (hae_D.and hae_step).mono fun ω ⟨hDω, hSω⟩ => ?_
  have hD_tendsto : Tendsto (fun L : ℕ => dyadicBlockSup f a L (2 ^ L) ω) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hDω.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun L => Real.sqrt_sq (dyadicBlockSup_nonneg f a L (2 ^ L) ω)
  let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, a n * f n ω
  let C_sq : ℝ := ∑' L : ℕ, ((L + 1 : ℝ) ^ 2) * (S (2 ^ (L + 1)) - S (2 ^ L)) ^ 2
  have hC_nn : 0 ≤ C_sq := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let tailInvSq : ℕ → ℝ := fun M => ∑' r : ℕ, (((M + r : ℕ) + 1 : ℝ) ^ 2)⁻¹
  have htail_nn : ∀ M : ℕ, 0 ≤ tailInvSq M := fun _ => tsum_nonneg fun _ => by positivity
  have h_cauchy_2 : CauchySeq (fun K : ℕ => S (2 ^ K)) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have htail_tendsto : Tendsto tailInvSq atTop (𝓝 0) := by
      have h_eq : ∀ M : ℕ, tailInvSq M =
          (∑' L : ℕ, ((L + 1 : ℝ) ^ 2)⁻¹) - ∑ L ∈ Finset.range M, ((L + 1 : ℝ) ^ 2)⁻¹ :=
        fun M => by
          have hsum := h_inv_summ.sum_add_tsum_nat_add M
          have htail_eq : ∑' i : ℕ, (((i + M : ℕ) + 1 : ℝ) ^ 2)⁻¹ = tailInvSq M :=
            tsum_congr fun i => by simp [Nat.add_comm i M]
          rw [htail_eq] at hsum; linarith
      rw [(funext h_eq : tailInvSq =
        fun M => (∑' L : ℕ, ((L + 1 : ℝ) ^ 2)⁻¹) - ∑ L ∈ Finset.range M, ((L + 1 : ℝ) ^ 2)⁻¹)]
      have hsub := (tendsto_const_nhds (x := ∑' L : ℕ, ((L + 1 : ℝ) ^ 2)⁻¹)).sub
        h_inv_summ.hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub
    rw [Metric.tendsto_atTop] at htail_tendsto
    obtain ⟨M₀, hM₀⟩ :=
      htail_tendsto (η ^ 2 / (C_sq + 1)) (div_pos (sq_pos_of_pos hη) (by linarith))
    have htel : ∀ a b : ℕ, a ≤ b →
        S (2 ^ b) - S (2 ^ a) = ∑ L ∈ Finset.Ico a b, (S (2 ^ (L + 1)) - S (2 ^ L)) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ← ih]; ring
    refine ⟨M₀, fun K₁ hK₁ K₂ hK₂ => ?_⟩
    wlog hle : K₁ ≤ K₂ generalizing K₁ K₂
    · rw [dist_comm]; exact this K₂ hK₂ K₁ hK₁ (le_of_not_ge hle)
    rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hη.le, sq_abs,
      show (S (2 ^ K₁) - S (2 ^ K₂)) ^ 2 = (S (2 ^ K₂) - S (2 ^ K₁)) ^ 2 by ring]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico K₁ K₂)
      (fun L : ℕ => ((L + 1 : ℝ))⁻¹) (fun L : ℕ => (L + 1 : ℝ) * (S (2 ^ (L + 1)) - S (2 ^ L)))
    have hprod_id : ∀ L ∈ Finset.Ico K₁ K₂,
        ((L + 1 : ℝ))⁻¹ * ((L + 1 : ℝ) * (S (2 ^ (L + 1)) - S (2 ^ L))) =
        S (2 ^ (L + 1)) - S (2 ^ L) := fun L _ =>
      inv_mul_cancel_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) _
    rw [Finset.sum_congr rfl hprod_id, ← htel K₁ K₂ hle] at hcs
    have h1_le : ∑ L ∈ Finset.Ico K₁ K₂, (((L + 1 : ℝ))⁻¹) ^ 2 ≤ tailInvSq M₀ := by
      have hshift : ∑ L ∈ Finset.Ico K₁ K₂, (((L + 1 : ℝ))⁻¹) ^ 2 =
          ∑ r ∈ Finset.Ico (K₁ - M₀) (K₂ - M₀), (((M₀ + r : ℕ) + 1 : ℝ))⁻¹ ^ 2 := by
        rw [← sum_Ico_shift (fun L : ℕ => (((L + 1 : ℝ))⁻¹) ^ 2) M₀ (K₁ - M₀) (K₂ - M₀),
          Nat.add_sub_of_le hK₁, Nat.add_sub_of_le hK₂]
      rw [hshift]
      have hcomp_summ : Summable (fun r : ℕ => (((M₀ + r : ℕ) + 1 : ℝ) ^ 2)⁻¹) :=
        (h_inv_summ.comp_injective (add_left_injective M₀)).congr fun r => by
          simp [Function.comp_apply, Nat.add_comm r M₀]
      simp only [inv_pow]
      exact hcomp_summ.sum_le_tsum (Finset.Ico (K₁ - M₀) (K₂ - M₀)) fun _ _ => by positivity
    have h2_le : ∑ L ∈ Finset.Ico K₁ K₂,
        ((L + 1 : ℝ) * (S (2 ^ (L + 1)) - S (2 ^ L))) ^ 2 ≤ C_sq := by
      have hrew : ∀ L : ℕ, ((L + 1 : ℝ) * (S (2 ^ (L + 1)) - S (2 ^ L))) ^ 2 =
          ((L + 1 : ℝ) ^ 2) * (S (2 ^ (L + 1)) - S (2 ^ L)) ^ 2 := fun _ => by ring
      simp_rw [hrew]
      exact hSω.sum_le_tsum (Finset.Ico K₁ K₂) fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have htail_lt : tailInvSq M₀ < η ^ 2 / (C_sq + 1) := by
      have h := hM₀ M₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn M₀)] at h
    calc (S (2 ^ K₂) - S (2 ^ K₁)) ^ 2 ≤ tailInvSq M₀ * C_sq :=
          hcs.trans (mul_le_mul h1_le h2_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (htail_nn M₀))
      _ ≤ tailInvSq M₀ * (C_sq + 1) := mul_le_mul_of_nonneg_left (by linarith) (htail_nn M₀)
      _ < (η ^ 2 / (C_sq + 1)) * (C_sq + 1) := mul_lt_mul_of_pos_right htail_lt (by linarith)
      _ = η ^ 2 := div_mul_cancel₀ (η ^ 2) (show C_sq + 1 ≠ 0 by linarith)
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete h_cauchy_2
  refine ⟨L₀, ?_⟩
  rw [Metric.tendsto_atTop] at hL₀ hD_tendsto ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hL₀ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := hD_tendsto (ε / 2) (half_pos hε)
  refine ⟨2 ^ (max M₁ M₂), fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hN
  let k : ℕ := Nat.log 2 N
  have hk_ge : max M₁ M₂ ≤ k := (Nat.le_log_iff_pow_le (by norm_num) hN_pos.ne').mpr hN
  have hk_le_N : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt_k1 : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hdiff_k : |S N - S (2 ^ k)| ≤ dyadicBlockSup f a k (2 ^ k) ω := by
    have hdiff : S N - S (2 ^ k) = ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ k + (N - 2 ^ k)), a j * f j ω := by
      simp only [S]; rw [Nat.add_sub_of_le hk_le_N, ← Finset.sum_Ico_eq_sub _ hk_le_N]
    rw [hdiff]; dsimp only [dyadicBlockSup]
    refine Finset.le_sup' (fun r => |∑ j ∈ Finset.Ico (2 ^ k) (2 ^ k + r), a j * f j ω|)
      (Finset.mem_Iic.mpr ?_)
    rw [pow_succ'] at hN_lt_k1; omega
  have h1 := hM₁ k (le_trans (le_max_left _ _) hk_ge)
  have h2 := hM₂ k (le_trans (le_max_right _ _) hk_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicBlockSup_nonneg f a k (2 ^ k) ω)] at h2
  rw [Real.dist_eq] at h1 ⊢
  calc |S N - L₀| = |(S N - S (2 ^ k)) + (S (2 ^ k) - L₀)| := by ring_nf
    _ ≤ |S N - S (2 ^ k)| + |S (2 ^ k) - L₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hdiff_k h2) h1
    _ = ε := add_halves ε

private lemma billingsleyConst_mul_two_pow_le {m : ℝ} (hm : 3 ≤ m) :
    billingsleyConst (m / 4) * (2 : ℝ) ^ m ≤ (64 : ℝ) ^ (2 * m) := by
  have hbc : billingsleyConst (m / 4) ≤ (64 : ℝ) ^ m := by
    have h := billingsleyConst_le_rpow (show 3 / 4 ≤ m / 4 by linarith)
    rwa [show 4 * (m / 4) = m by ring] at h
  calc billingsleyConst (m / 4) * (2 : ℝ) ^ m ≤ (64 : ℝ) ^ m * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hbc (Real.rpow_nonneg (by norm_num) _)
    _ = (128 : ℝ) ^ m := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    _ ≤ (4096 : ℝ) ^ m := Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    _ = (64 : ℝ) ^ (2 * m) := by
      rw [show (4096 : ℝ) = (64 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]

private lemma tendsto_left_approx {c : ℝ} (hc : 0 < c) :
    ∃ seq : ℕ → ℝ, (∀ j, 0 < seq j) ∧ (∀ j, seq j < c) ∧ Tendsto seq atTop (𝓝 c) := by
  refine ⟨fun j : ℕ => c * (1 - ((j + 2 : ℝ))⁻¹), fun j => ?_, fun j => ?_, ?_⟩
  · have hinv : ((j + 2 : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_pos hc (by linarith)
  · have : c * ((j + 2 : ℝ))⁻¹ > 0 :=
      mul_pos hc (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    linarith
  · have hsub_t : Tendsto (fun j : ℕ => 1 - ((j + 2 : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hsub_t; simpa using hsub_t.const_mul c

private lemma billingsley_half_lim {P : ℝ≥0∞} {m' lam' U' : ℝ}
    (hlam' : 0 < lam')
    (h_delta : ∀ δ : ℝ, 0 < δ → δ < lam' / 2 →
      P ≤ ENNReal.ofReal (billingsleyConst (m' / 4) * δ ^ (-m') * U' ^ (m' / 2))) :
    P ≤ ENNReal.ofReal (billingsleyConst (m' / 4) * (2 : ℝ) ^ m' / lam' ^ m' * U' ^ (m' / 2)) := by
  obtain ⟨δseq, hδ_pos, hδ_lt, hδ_tendsto⟩ := tendsto_left_approx (half_pos hlam')
  have hR_tendsto := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((Tendsto.rpow_const (p := -m') hδ_tendsto (Or.inl (half_pos hlam').ne')).const_mul
      (billingsleyConst (m' / 4))).mul_const (U' ^ (m' / 2)))
  have hle_lim := ge_of_tendsto' hR_tendsto fun j => h_delta (δseq j) (hδ_pos j) (hδ_lt j)
  have hpow_half : (lam' / 2) ^ (-m') = (2 : ℝ) ^ m' / lam' ^ m' := by
    rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hlam'.le, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num), inv_inv, Real.rpow_neg hlam'.le, inv_eq_one_div, mul_one_div]
  refine hle_lim.trans_eq ?_; rw [hpow_half]; exact congrArg ENNReal.ofReal (by ring)

private lemma exists_range_ge_of_Ico_ge (g : ℕ → ℝ) {N₀ My K : ℕ} {δ : ℝ}
    (hN₀_le_My : N₀ ≤ My) (hMy_le_NK : My ≤ N₀ + K)
    (h2δ : 2 * δ ≤ |∑ n ∈ Finset.Ico My (N₀ + K), g n|) :
    ∃ k ≤ K, δ ≤ |∑ r ∈ Finset.range k, g (N₀ + r)| := by
  have hsplit_ico : ∑ n ∈ Finset.Ico My (N₀ + K), g n =
      (∑ r ∈ Finset.range K, g (N₀ + r)) - (∑ r ∈ Finset.range (My - N₀), g (N₀ + r)) := by
    rw [← sum_Ico_add g N₀ K, ← sum_Ico_add g N₀ (My - N₀), Nat.add_sub_of_le hN₀_le_My,
      ← Finset.Ico_union_Ico_eq_Ico hN₀_le_My hMy_le_NK,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]; ring
  have htri2 : |∑ n ∈ Finset.Ico My (N₀ + K), g n| ≤
      |∑ r ∈ Finset.range K, g (N₀ + r)| + |∑ r ∈ Finset.range (My - N₀), g (N₀ + r)| := by
    rw [hsplit_ico]
    simpa using abs_sub (∑ r ∈ Finset.range K, g (N₀ + r))
      (∑ r ∈ Finset.range (My - N₀), g (N₀ + r))
  by_cases h1 : δ ≤ |∑ r ∈ Finset.range K, g (N₀ + r)|
  · exact ⟨K, le_rfl, h1⟩
  · push Not at h1; exact ⟨My - N₀, by omega, by linarith⟩

private lemma finite_billingsley_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ)
    {x m : ℝ} (hx : 0 ≤ x) (hm : 2 < m) (hu_summ : Summable (fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n))
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ k ≤ K, δ ≤ |∑ r ∈ Finset.range k, a ((⌊x⌋₊ + 1) + r) * f ((⌊x⌋₊ + 1) + r) ω|} ≤
      ENNReal.ofReal (billingsleyConst (m / 4) * δ ^ (-m) *
        (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  let N₀ : ℕ := ⌊x⌋₊ + 1
  have hx_lt_iff : ∀ n : ℕ, x < (n : ℝ) ↔ N₀ ≤ n := fun n => by
    simp only [N₀, Nat.add_one_le_iff, Nat.floor_lt hx]
  let u : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
      (m - 1) ^ ArithmeticFunction.cardDistinctFactors n
  have hu_nonneg : ∀ n, 0 ≤ u n := fun _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (by linarith) _)
  have hu_tail_summ : Summable (fun n : ℕ => if x < (n : ℝ) then u n else 0) :=
    hu_summ.of_nonneg_of_le (fun n => by by_cases hn : x < (n : ℝ) <;> simp [hn, hu_nonneg n])
      (fun n => by
        by_cases hn : x < (n : ℝ)
        · simp [hn, u]
        · simp only [hn, ↓reduceIte]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (by linarith) _))
  have hbill := billingsley_maximal_inequality μ (show 1 / 2 < m / 4 by linarith) K
    (fun r ω => a (N₀ + r) * f (N₀ + r) ω) (fun r => u (N₀ + r)) (fun _ => hu_nonneg _)
    (fun i j hij hjK lam' hlam' => ?_) δ hδ
  · refine hbill.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(4 * (m / 4)) = -m by ring, show 2 * (m / 4) = m / 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (billingsleyConst_pos (by linarith)).le
      (Real.rpow_nonneg hδ.le _))
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => hu_nonneg _) ?_ (by positivity)
    let emb : ℕ ↪ ℕ := ⟨fun r => N₀ + r, add_right_injective N₀⟩
    have hsum_eq : ∑ r ∈ Finset.range K, u (N₀ + r) =
        ∑ n ∈ (Finset.range K).map emb, if x < (n : ℝ) then u n else 0 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [emb, Function.Embedding.coeFn_mk]
      rw [ite_eq_left_iff.mpr fun hnot =>
        absurd ((hx_lt_iff _).mpr (Nat.le_add_right _ _)) hnot]
    rw [hsum_eq]
    exact hu_tail_summ.sum_le_tsum _ fun n _ => by
      by_cases hn : x < (n : ℝ) <;> simp [hn, hu_nonneg n]
  · rw [show -(4 * (m / 4)) = -m by ring, show 2 * (m / 4) = m / 2 by ring]
    have hdiff_sum : ∀ ω, ∑ r ∈ Finset.range j, a (N₀ + r) * f (N₀ + r) ω -
        ∑ r ∈ Finset.range i, a (N₀ + r) * f (N₀ + r) ω =
        ∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω := fun ω => by
      rw [← Finset.sum_Ico_eq_sub _ hij]
      exact (sum_Ico_shift (fun n => a n * f n ω) N₀ i j).symm
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun ω => |∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω| ^ m)
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) m) (by
        have hm_meas : Measurable (fun ω =>
            |∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω| ^ m) :=
          (continuous_abs.measurable.comp (Finset.measurable_sum _ fun n _ =>
            (hf.measurable n).const_mul _)).pow_const m
        refine Integrable.of_bound hm_meas.aestronglyMeasurable
          ((∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), |a n|) ^ m)
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) m)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul]
        nlinarith [abs_nonneg (a n), hf.abs_le_one n ω])
      (lam' ^ m)
    have hset_eq : {ω | lam' ≤ |∑ r ∈ Finset.range j, a (N₀ + r) * f (N₀ + r) ω -
          ∑ r ∈ Finset.range i, a (N₀ + r) * f (N₀ + r) ω|} =
        {ω | lam' ^ m ≤ |∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω| ^ m} := by
      ext ω
      simp only [hdiff_sum]
      exact (Real.rpow_le_rpow_iff hlam'.le (abs_nonneg _) (by linarith)).symm
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ
      {ω | lam' ^ m ≤ |∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω| ^ m})]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbon := bonami_halasz_moment_inequality hf (Finset.Ico (N₀ + i) (N₀ + j)) a
      (show 2 ≤ m by linarith)
    rw [sum_Ico_shift u N₀ i j] at hbon
    have h_div : μ.real {ω | lam' ^ m ≤ |∑ n ∈ Finset.Ico (N₀ + i) (N₀ + j), a n * f n ω| ^ m} ≤
        lam' ^ (-m) * (∑ r ∈ Finset.Ico i j, u (N₀ + r)) ^ (m / 2) := by
      rw [Real.rpow_neg hlam'.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hlam' m)]
      exact hmarkov.trans hbon
    simpa [Measure.real] using h_div

/-- Lemma 2.1 (`sign_changes_III_revision.tex`, Section 2.4): tail supremum
probability bound for a Rademacher random multiplicative function. -/
theorem lemma_maximal_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ)
    {x m lam : ℝ} (hx : 1 ≤ x) (hm : 2 < m) (hlam : 0 < lam) (hu_summ : Summable (fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n)) :
    μ {ω | ∃ y > x, lam ≤ |∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0|} ≤
      ENNReal.ofReal (billingsleyConst (m / 4) * (2 : ℝ) ^ m / lam ^ m *
        (∑' n : ℕ, if x < (n : ℝ) then (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  let N₀ : ℕ := ⌊x⌋₊ + 1
  refine billingsley_half_lim hlam fun δ hδ0 hδ_lt => ?_
  let E : ℕ → Set Ω := fun K =>
    {ω | ∃ k ≤ K, δ ≤ |∑ r ∈ Finset.range k, a (N₀ + r) * f (N₀ + r) ω|}
  have hE_mono : Monotone E := fun _ _ hK _ ⟨k, hk, h⟩ => ⟨k, hk.trans hK, h⟩
  have hsub : {ω | ∃ y > x, lam ≤ |∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0|} ⊆
      ⋃ K : ℕ, E K := by
    rintro ω ⟨y, hyx, hy⟩
    have hy_pos : 0 < y := by linarith
    have htsum_ne : (∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0) ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hy
      linarith
    have hsumm_y : Summable (fun n : ℕ => if y < (n : ℝ) then a n * f n ω else 0) :=
      by_contra fun hnot => htsum_ne (tsum_eq_zero_of_not_summable hnot)
    have htend := hsumm_y.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M₁, hM₁⟩ := htend (lam - 2 * δ) (by linarith)
    let My : ℕ := ⌊y⌋₊ + 1
    have hN₀_le_My : N₀ ≤ My := Nat.add_le_add_right (Nat.floor_le_floor hyx.le) 1
    let K : ℕ := max M₁ My - N₀
    have hMy_le_NK : My ≤ N₀ + K := by dsimp only [K]; omega
    have hpart := hM₁ (N₀ + K) (by dsimp only [K]; omega)
    rw [Real.dist_eq] at hpart
    have hsum_Ico : ∑ n ∈ Finset.range (N₀ + K), (if y < (n : ℝ) then a n * f n ω else 0) =
        ∑ n ∈ Finset.Ico My (N₀ + K), a n * f n ω := by
      rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le My) hMy_le_NK,
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 My (N₀ + K))]
      have hzero : ∑ n ∈ Finset.Ico 0 My, (if y < (n : ℝ) then a n * f n ω else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          simp only [Finset.mem_Ico, My, Nat.lt_add_one_iff] at hn
          have hn_le : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hy_pos.le)
          by_cases hlt : y < (n : ℝ)
          · linarith
          · simp [hlt]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Ico, My, Nat.add_one_le_iff, Nat.floor_lt hy_pos.le] at hn
      simp [hn.1]
    rw [hsum_Ico] at hpart
    have h2δ : 2 * δ ≤ |∑ n ∈ Finset.Ico My (N₀ + K), a n * f n ω| := by
      have htri := abs_sub_abs_le_abs_sub (∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0)
        (∑ n ∈ Finset.Ico My (N₀ + K), a n * f n ω)
      rw [abs_sub_comm] at htri
      linarith
    exact Set.mem_iUnion.mpr ⟨K, exists_range_ge_of_Ico_ge (fun n => a n * f n ω)
      hN₀_le_My hMy_le_NK h2δ⟩
  exact (measure_mono hsub).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hE_mono) fun K =>
    finite_billingsley_tail_bound hf a (by linarith) hm hu_summ K hδ0)

/-- Lemma 2.1 with closed-form exponential constant `(64 : ℝ) ^ (2 * m)` for `3 \le m`. -/
theorem lemma_maximal_inequality_of_three_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) (a : ℕ → ℝ)
    {x m lam : ℝ} (hx : 1 ≤ x) (hm : 3 ≤ m) (hlam : 0 < lam) (hu_summ : Summable (fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n)) :
    μ {ω | ∃ y > x, lam ≤ |∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0|} ≤
      ENNReal.ofReal ((64 : ℝ) ^ (2 * m) / lam ^ m * (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (a n) ^ 2 *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  have hm1 : 0 ≤ m - 1 := by linarith
  refine (lemma_maximal_inequality hf a hx (by linarith) hlam hu_summ).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (billingsleyConst_mul_two_pow_le hm) (Real.rpow_nonneg hlam.le _))
      (Real.rpow_nonneg (tsum_nonneg fun n => by
        by_cases hn : x < (n : ℝ)
        · simp only [hn, ↓reduceIte]; positivity
        · simp only [hn, ↓reduceIte, le_rfl]) _)))

private lemma summable_moebius_rpow_cardDistinctFactors {σ m : ℝ} (hσ : 1 / 2 < σ) (hm : 2 < m) :
    Summable (fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * ((if 1 ≤ n then (n : ℝ) ^ (-σ) else 0)) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n) := by
  have hm1 : 0 ≤ m - 1 := by linarith
  let ε : ℝ := (2 * σ - 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  let P₀ : ℕ := ⌈(m - 1) ^ (1 / ε)⌉₊ + 2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (by linarith : -(σ + 1 / 2) < -1)).mul_left ((m - 1) ^ P₀))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, ArithmeticFunction.map_zero, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (pow_nonneg hm1 _) (Real.rpow_nonneg le_rfl _)
  · have hn1 : 1 ≤ n := hn_pos
    simp only [hn1, ↓reduceIte]
    have hμ_le : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
    have h_card_split : ArithmeticFunction.cardDistinctFactors n =
        (n.primeFactors.filter (· < P₀)).card + (n.primeFactors.filter (¬ · < P₀)).card :=
      (Finset.card_filter_add_card_filter_not (· < P₀) (s := n.primeFactors)).symm
    have h_small : (n.primeFactors.filter (· < P₀)).card ≤ P₀ :=
      (Finset.card_le_card fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans
        (by simp)
    have h_large : (m - 1) ^ (n.primeFactors.filter (¬ · < P₀)).card ≤ (n : ℝ) ^ ε := by
      have h_prod_gen : ∀ s : Finset ℕ, (∀ p ∈ s, P₀ ≤ p) →
          (m - 1) ^ s.card ≤ ∏ p ∈ s, (p : ℝ) ^ ε := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hp ih =>
          intro hs_ge
          rw [Finset.card_insert_of_notMem hp, pow_succ', Finset.prod_insert hp]
          have hP₀_le : P₀ ≤ p := hs_ge p (Finset.mem_insert_self p s)
          have hceil_le : (⌈(m - 1) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (show ⌈(m - 1) ^ (1 / ε)⌉₊ ≤ p by dsimp only [P₀] at hP₀_le; omega)
          have h1 : (m - 1) ^ (1 / ε) ≤ (p : ℝ) := (Nat.le_ceil _).trans hceil_le
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hm1 _) h1 hε.le
          rw [← Real.rpow_mul hm1, one_div_mul_cancel hε.ne', Real.rpow_one] at h2
          exact mul_le_mul h2 (ih fun q hq => hs_ge q (Finset.mem_insert_of_mem hq))
            (pow_nonneg hm1 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h_prod := h_prod_gen (n.primeFactors.filter (¬ · < P₀))
        fun _ hp => not_lt.mp (Finset.mem_filter.mp hp).2
      have hprod_rpow : ∀ s : Finset ℕ,
          (∏ p ∈ s, (p : ℝ) ^ ε) = ((∏ p ∈ s, p : ℕ) : ℝ) ^ ε := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert q s hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.cast_mul, ih,
            Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg _)]
      have h_prod_le_n : ∏ p ∈ n.primeFactors.filter (¬ · < P₀), (p : ℝ) ^ ε ≤ (n : ℝ) ^ ε := by
        have hnat : (∏ p ∈ n.primeFactors.filter (¬ · < P₀), p) ≤ n :=
          Nat.le_of_dvd hn_pos (dvd_trans
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
            (Nat.prod_primeFactors_dvd n))
        rw [hprod_rpow]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat) hε.le
      exact h_prod.trans h_prod_le_n
    have h_omega :
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n ≤ (m - 1) ^ P₀ * (n : ℝ) ^ ε := by
      rw [h_card_split, pow_add]
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) h_small) h_large
        (by positivity) (by positivity)
    have hrpow_eq : ((n : ℝ) ^ (-σ)) ^ 2 * (n : ℝ) ^ ε = (n : ℝ) ^ (-(σ + 1 / 2)) := by
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos_r.le,
        ← Real.rpow_add hn_pos_r]
      congr 1; simp only [ε]; ring
    calc (ArithmeticFunction.moebius n : ℝ) ^ 2 * ((n : ℝ) ^ (-σ)) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n
        ≤ 1 * ((n : ℝ) ^ (-σ)) ^ 2 * ((m - 1) ^ P₀ * (n : ℝ) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)) h_omega
            (by positivity) (by positivity)
      _ = (m - 1) ^ P₀ * (n : ℝ) ^ (-(σ + 1 / 2)) := by rw [← hrpow_eq]; ring

private lemma moebius_rpow_tail_eq {σ x m : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, if x < (n : ℝ) then
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * ((if 1 ≤ n then (n : ℝ) ^ (-σ) else 0)) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) =
    ∑' n : ℕ, if x < (n : ℝ) then
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0 := by
  refine tsum_congr fun n => ?_
  by_cases hxn : x < (n : ℝ)
  · have hn1 : 1 ≤ n := by exact_mod_cast (lt_of_le_of_lt hx hxn).le
    simp only [hxn, hn1, ↓reduceIte]
    congr 1
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    simp only [Nat.cast_ofNat]
    congr 1; congr 1; ring
  · simp [hxn]

private lemma billingsley_to_sixty_four_bound {P : ℝ≥0∞} {σ x m lam : ℝ}
    (hm : 3 ≤ m) (hlam : 0 < lam)
    (h : P ≤ ENNReal.ofReal (billingsleyConst (m / 4) * (2 : ℝ) ^ m / lam ^ m *
      (∑' n : ℕ, if x < (n : ℝ) then
        (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2))) :
    P ≤ ENNReal.ofReal ((64 : ℝ) ^ (2 * m) / lam ^ m *
      (∑' n : ℕ, if x < (n : ℝ) then
        (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  have hm1 : 0 ≤ m - 1 := by linarith
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (billingsleyConst_mul_two_pow_le hm) (Real.rpow_nonneg hlam.le _))
    (Real.rpow_nonneg (tsum_nonneg fun n => by
      by_cases hn : x < (n : ℝ)
      · simp only [hn, ↓reduceIte]; positivity
      · simp only [hn, ↓reduceIte, le_rfl]) _)))

/-- Specialization of Lemma 2.1 (`lemma_maximal_inequality`) to `a(n) = n^{-\sigma}` for
`\sigma > 1/2`, expressed directly in terms of `tailSum`. -/
theorem lemma_maximal_inequality_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ x m lam : ℝ} (hσ : 1 / 2 < σ) (hx : 1 ≤ x) (hm : 2 < m) (hlam : 0 < lam) :
    μ {ω | ∃ y > x, lam ≤ |tailSum f σ y ω|} ≤
      ENNReal.ofReal (billingsleyConst (m / 4) * (2 : ℝ) ^ m / lam ^ m *
        (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  let a : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0
  have hbase := lemma_maximal_inequality hf a hx hm hlam
    (summable_moebius_rpow_cardDistinctFactors hσ hm)
  have hset : {ω | ∃ y > x, lam ≤ |tailSum f σ y ω|} =
      {ω | ∃ y > x, lam ≤ |∑' n : ℕ, if y < (n : ℝ) then a n * f n ω else 0|} := by
    ext ω
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [tailSum_def]
    refine iff_of_eq (congrArg (lam ≤ ·) (congrArg (abs : ℝ → ℝ) (tsum_congr fun n => ?_)))
    dsimp only [a]
    by_cases hyn : y < (n : ℝ)
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => by subst h0; simp at hyn; linarith
      simp only [hyn, hn1, ↓reduceIte]
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]; ring
    · simp [hyn]
  rw [hset]; refine hbase.trans_eq ?_; rw [moebius_rpow_tail_eq hx]

/-- Specialization of Lemma 2.1 (`lemma_maximal_inequality_of_three_le`) to `a(n) = n^{-\sigma}`
for `\sigma > 1/2` and `3 \le m`, with constant `(64 : ℝ) ^ (2 * m)`. -/
theorem lemma_maximal_inequality_rpow_of_three_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ x m lam : ℝ} (hσ : 1 / 2 < σ) (hx : 1 ≤ x) (hm : 3 ≤ m) (hlam : 0 < lam) :
    μ {ω | ∃ y > x, lam ≤ |tailSum f σ y ω|} ≤ ENNReal.ofReal ((64 : ℝ) ^ (2 * m) / lam ^ m *
        (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) :=
  billingsley_to_sixty_four_bound hm hlam
    (lemma_maximal_inequality_rpow hf hσ hx (by linarith : 2 < m) hlam)

/-- Tail supremum probability bound (Lemma 2.1) for the almost-sure limit `L` of
`partialSum f \sigma N` when `\sigma > 1/2` and `3 \le m`. -/
theorem lemma_maximal_inequality_rpow_of_three_le_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ x m lam : ℝ} (hσ : 1 / 2 < σ) (hx : 1 ≤ x) (hm : 3 ≤ m) (hlam : 0 < lam) :
    μ {ω | ∃ L : ℝ, Tendsto (fun N : ℕ => partialSum f σ N ω) atTop (𝓝 L) ∧
        ∃ y > x, lam ≤ |L - partialSum f σ y ω|} ≤
      ENNReal.ofReal ((64 : ℝ) ^ (2 * m) / lam ^ m *
        (∑' n : ℕ, if x < (n : ℝ) then
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
            (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) ^ (m / 2)) := by
  let a : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0
  have hu_summ := summable_moebius_rpow_cardDistinctFactors hσ (by linarith : 2 < m)
  let N₀ : ℕ := ⌊x⌋₊ + 1
  have hN₀_ge2 : 2 ≤ N₀ := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    dsimp only [N₀]; omega
  refine billingsley_to_sixty_four_bound hm hlam ?_
  rw [← moebius_rpow_tail_eq (σ := σ) (m := m) hx]
  refine billingsley_half_lim hlam fun δ hδ0 hδ_lt => ?_
  let E : ℕ → Set Ω := fun K =>
    {ω | ∃ k ≤ K, δ ≤ |∑ r ∈ Finset.range k, a (N₀ + r) * f (N₀ + r) ω|}
  have hE_mono : Monotone E := fun _ _ hK _ ⟨k, hk, h⟩ => ⟨k, hk.trans hK, h⟩
  have hsub : {ω | ∃ L : ℝ, Tendsto (fun N : ℕ => partialSum f σ N ω) atTop (𝓝 L) ∧
        ∃ y > x, lam ≤ |L - partialSum f σ y ω|} ⊆ ⋃ K : ℕ, E K := by
    rintro ω ⟨L, hL, y, hyx, hy⟩
    have hpartial_eq : ∀ z : ℝ,
        partialSum f σ z ω = ∑ n ∈ Finset.Ico 1 (⌊z⌋₊ + 1), a n * f n ω := by
      intro z
      rw [partialSum_def, ← Finset.Ico_add_one_right_eq_Icc]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      simp only [a, hn1, ↓reduceIte, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      ring
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨M₁, hM₁⟩ := hL (lam - 2 * δ) (by linarith)
    let My : ℕ := ⌊y⌋₊ + 1
    have hN₀_le_My : N₀ ≤ My := Nat.add_le_add_right (Nat.floor_le_floor hyx.le) 1
    let K : ℕ := max (M₁ + 1) My - N₀
    have hMy_le_NK : My ≤ N₀ + K := by dsimp only [K]; omega
    let N : ℕ := N₀ + K - 1
    have hpart := hM₁ N (by dsimp only [N, K]; omega)
    rw [Real.dist_eq, abs_sub_comm] at hpart
    have hdiff_partial : partialSum f σ (N : ℝ) ω - partialSum f σ y ω =
        ∑ n ∈ Finset.Ico My (N₀ + K), a n * f n ω := by
      rw [hpartial_eq (N : ℝ), Nat.floor_natCast, show N + 1 = N₀ + K by dsimp only [N, K]; omega,
        hpartial_eq y]
      change (∑ n ∈ Finset.Ico 1 (N₀ + K), a n * f n ω) - (∑ n ∈ Finset.Ico 1 My, a n * f n ω) = _
      rw [← Finset.Ico_union_Ico_eq_Ico (show 1 ≤ My by omega) hMy_le_NK,
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 My (N₀ + K))]
      ring
    have h2δ : 2 * δ ≤ |∑ n ∈ Finset.Ico My (N₀ + K), a n * f n ω| := by
      have htri := abs_add_le (L - partialSum f σ (N : ℝ) ω)
        (partialSum f σ (N : ℝ) ω - partialSum f σ y ω)
      rw [sub_add_sub_cancel, hdiff_partial] at htri
      linarith
    exact Set.mem_iUnion.mpr ⟨K, exists_range_ge_of_Ico_ge (fun n => a n * f n ω)
      hN₀_le_My hMy_le_NK h2δ⟩
  exact (measure_mono hsub).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hE_mono) fun K =>
    finite_billingsley_tail_bound hf a (by linarith) (by linarith) hu_summ K hδ0)

end RademacherMenshovAndLemma21

section Hoeffding

/-- For `\sigma > 1/2`, the prime reciprocal series `\sum_p p^{-2\sigma}` is summable. -/
theorem prime_rpow_two_mul_summable {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun p : Nat.Primes => (p.1 : ℝ) ^ (-(2 * σ))) :=
  Nat.Primes.summable_rpow.mpr (by linarith)

/-- For `\sigma > 1/2`, the ordered partial sums `\sum_{p \le k} f(p) p^{-\sigma}` of the prime
random Dirichlet series converge almost surely as `k \to \infty`. -/
theorem primeDirichletSeries_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto
      (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
      atTop (𝓝 L) := by
  classical
  let ε : ℝ := (2 * σ - 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  let b : ℕ → ℝ := fun n => if n.Prime then (n : ℝ) ^ (-σ) else 0
  have hb_summ : Summable (fun n : ℕ => b n ^ 2 * (Real.log n) ^ 2) := by
    have hC_le : ∀ n : ℕ, 1 ≤ n → (Real.log n) ^ 2 ≤ (2 / ε) ^ 2 * (n : ℝ) ^ ε := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlog : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (ε / 2))
        rw [Real.log_rpow hn_pos] at h
        have h1 : (ε / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by linarith
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / ε by positivity)
        rwa [← mul_assoc, div_mul_div_cancel₀ hε.ne', div_self (by norm_num), one_mul] at this
      calc (Real.log (n : ℝ)) ^ 2 ≤ ((2 / ε) * (n : ℝ) ^ (ε / 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog 2
        _ = (2 / ε) ^ 2 * ((n : ℝ) ^ (ε / 2)) ^ 2 := by ring
        _ = (2 / ε) ^ 2 * (n : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hn_pos.le]
          congr 2
          ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_nat_rpow.mpr (by linarith : -(σ + 1 / 2) < -1)).mul_left ((2 / ε) ^ 2))
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [b, Nat.not_prime_zero, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    · by_cases hp : n.Prime
      · simp only [b, hp, ↓reduceIte]
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hrpow : ((n : ℝ) ^ (-σ)) ^ 2 * (n : ℝ) ^ ε = (n : ℝ) ^ (-(σ + 1 / 2)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos_r.le,
            ← Real.rpow_add hn_pos_r]
          congr 1; simp only [ε]; ring
        calc ((n : ℝ) ^ (-σ)) ^ 2 * (Real.log n) ^ 2
            ≤ ((n : ℝ) ^ (-σ)) ^ 2 * ((2 / ε) ^ 2 * (n : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left (hC_le n hn_pos) (sq_nonneg _)
          _ = (2 / ε) ^ 2 * (n : ℝ) ^ (-(σ + 1 / 2)) := by rw [← hrpow]; ring
      · simp only [b, hp, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul]
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine (rademacher_menshov_ae_tendsto hf b hb_summ).mono fun ω ⟨L, hL⟩ => ⟨L, ?_⟩
  refine (hL.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
  have hsum_eq : ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ =
      ∑ n ∈ (Finset.range (k + 1)).filter Nat.Prime, (n : ℝ) ^ (-σ) * f n ω := by
    refine Finset.sum_bij (fun p _ => p.1)
      (fun p hp => by simp only [Finset.mem_subtype, Finset.mem_Iic] at hp
                      simp [Nat.lt_succ_iff.mpr hp, p.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun n hn => by simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hn
                      exact ⟨⟨n, hn.2⟩, by simp [hn.1], rfl⟩)
      (fun p _ => by rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg p.1)]; ring)
  dsimp only [Function.comp_apply]; rw [hsum_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_; by_cases hp : n.Prime <;> simp [b, hp]

private def smoothPrimeSet (P : Finset Nat.Primes) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → ∃ p ∈ P, p.1 = q}

private lemma smoothPrimeSet_euler_product (P : Finset Nat.Primes) {s : ℝ} (hs : 1 < s) :
    Summable ((smoothPrimeSet P).indicator (fun n : ℕ => (n : ℝ) ^ (-s))) ∧
    ∏ p ∈ P, (1 - (p.1 : ℝ) ^ (-s))⁻¹ =
      ∑' n : ℕ, (smoothPrimeSet P).indicator (fun n : ℕ => (n : ℝ) ^ (-s)) n := by
  have h_summ : ∀ Q : Finset Nat.Primes,
      Summable ((smoothPrimeSet Q).indicator (fun n : ℕ => (n : ℝ) ^ (-s))) := fun Q =>
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).of_nonneg_of_le
      (fun n => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) n)
      (fun n => by
        by_cases hn : n ∈ smoothPrimeSet Q <;> simp [hn, Real.rpow_nonneg (Nat.cast_nonneg _) _])
  refine ⟨h_summ P, ?_⟩
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; symm; rw [tsum_eq_single 1]
    · have h1 : 1 ∈ smoothPrimeSet ∅ :=
        ⟨le_rfl, fun q hq hdvd => absurd (Nat.dvd_one.mp hdvd) hq.ne_one⟩
      simp [Set.indicator_of_mem h1]
    · intro n hn
      have hnot : n ∉ smoothPrimeSet ∅ := by
        rintro ⟨hn1, hfac⟩
        obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        rcases hfac q hq hdvd with ⟨p, hp, _⟩; exact Finset.notMem_empty p hp
      exact Set.indicator_of_notMem hnot _
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, ih]
    have hp_lt1 : (p.1 : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have hp_nonneg : 0 ≤ (p.1 : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hrpow_k : ∀ k : ℕ, ((p.1 : ℝ) ^ (-s)) ^ k = ((p.1 ^ k : ℕ) : ℝ) ^ (-s) := fun k => by
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p.1 : ℝ) ^ (-s)) k, ← Real.rpow_natCast (p.1 : ℝ) k,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
    have hgeom : (1 - (p.1 : ℝ) ^ (-s))⁻¹ = ∑' k : ℕ, ((p.1 ^ k : ℕ) : ℝ) ^ (-s) := by
      rw [← tsum_geometric_of_lt_one hp_nonneg hp_lt1]; exact tsum_congr hrpow_k
    have hgeom_summ : Summable (fun k : ℕ => ((p.1 ^ k : ℕ) : ℝ) ^ (-s)) :=
      (summable_geometric_of_lt_one hp_nonneg hp_lt1).congr hrpow_k
    rw [hgeom, hgeom_summ.tsum_mul_tsum (h_summ P) (hgeom_summ.mul_of_nonneg (h_summ P)
      (fun _ => by positivity)
      (fun n => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) n))]
    let emb : ℕ × ℕ → ℕ := fun km => p.1 ^ km.1 * km.2
    have h_bij : ∀ n ∈ smoothPrimeSet (insert p P),
        ∃! km : ℕ × ℕ, km.2 ∈ smoothPrimeSet P ∧ emb km = n := by
      intro n ⟨hn1, hfac⟩
      let k : ℕ := n.factorization p.1
      let m : ℕ := n / p.1 ^ k
      have hpk_dvd : p.1 ^ k ∣ n := Nat.ordProj_dvd n p.1
      have hm_eq : p.1 ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 1 ≤ m :=
        Nat.one_le_iff_ne_zero.mpr fun hm0 => by rw [hm0, mul_zero] at hm_eq; omega
      have hp_not_dvd_m : ¬ p.1 ∣ m := Nat.not_dvd_ordCompl p.2 (by omega)
      have hm_smooth : m ∈ smoothPrimeSet P := by
        refine ⟨hm_pos, fun q hq hqm => ?_⟩
        rcases hfac q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hpk_dvd)) with ⟨r, hr, rfl⟩
        rcases Finset.mem_insert.mp hr with rfl | hrP
        · exact absurd hqm hp_not_dvd_m
        · exact ⟨r, hrP, rfl⟩
      refine ⟨(k, m), ⟨hm_smooth, hm_eq⟩, ?_⟩
      rintro ⟨k', m'⟩ ⟨hm', hkm'⟩
      have hp_not_dvd_m' : ¬ p.1 ∣ m' := fun hdvd => by
        rcases hm'.2 p.1 p.2 hdvd with ⟨r, hrP, hrp⟩; exact hp (Subtype.ext hrp ▸ hrP)
      have hm'_ne0 : m' ≠ 0 := Nat.one_le_iff_ne_zero.mp hm'.1
      have hm_ne0 : m ≠ 0 := by omega
      have hk'_eq : k' = k := by
        have hfac_eq := congrArg (fun x => x.factorization p.1) (hkm'.trans hm_eq.symm)
        dsimp only [emb] at hfac_eq
        simp only [Nat.factorization_mul (pow_ne_zero _ p.2.ne_zero) hm'_ne0,
          Nat.factorization_mul (pow_ne_zero _ p.2.ne_zero) hm_ne0,
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          p.2.factorization_self, mul_one, Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_m',
          Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_m, add_zero] at hfac_eq
        exact hfac_eq
      subst hk'_eq
      have hm'_eq : m' = m := Nat.eq_of_mul_eq_mul_left (pow_pos p.2.pos _) (hkm'.trans hm_eq.symm)
      subst hm'_eq; rfl
    have h_to_smooth : ∀ km : ℕ × ℕ, km.2 ∈ smoothPrimeSet P →
        emb km ∈ smoothPrimeSet (insert p P) := by
      rintro ⟨k, m⟩ ⟨hm1, hmfac⟩
      refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ p.2.ne_zero) (by omega)), ?_⟩
      intro q hq hdvd
      rcases hq.dvd_mul.mp hdvd with hqp | hqm
      · exact ⟨p, Finset.mem_insert_self p P,
          ((Nat.prime_dvd_prime_iff_eq hq p.2).mp (hq.dvd_of_dvd_pow hqp)).symm⟩
      · rcases hmfac q hq hqm with ⟨r, hrP, hrq⟩; exact ⟨r, Finset.mem_insert_of_mem hrP, hrq⟩
    have h1 : (∑' km : ℕ × ℕ, ((p.1 ^ km.1 : ℕ) : ℝ) ^ (-s) *
        (smoothPrimeSet P).indicator (fun n : ℕ => (n : ℝ) ^ (-s)) km.2) =
        ∑' km : {km : ℕ × ℕ // km.2 ∈ smoothPrimeSet P}, ((emb km.1 : ℕ) : ℝ) ^ (-s) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {km : ℕ × ℕ | km.2 ∈ smoothPrimeSet P})]
      · refine tsum_congr fun ⟨⟨k, m⟩, hm⟩ => ?_
        simp only [Set.mem_ofPred_eq] at hm; rw [Set.indicator_of_mem hm]
        simp only [emb, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      · intro km hsupp; simp only [Function.mem_support, ne_eq] at hsupp
        by_contra hnot; have hnot' : km.2 ∉ smoothPrimeSet P := hnot
        rw [Set.indicator_of_notMem hnot', mul_zero] at hsupp; exact hsupp rfl
    have h2 : (∑' n : ℕ, (smoothPrimeSet (insert p P)).indicator (fun n : ℕ => (n : ℝ) ^ (-s)) n) =
        ∑' n : {n : ℕ // n ∈ smoothPrimeSet (insert p P)}, (n.1 : ℝ) ^ (-s) := by
      rw [← tsum_subtype_eq_of_support_subset (s := smoothPrimeSet (insert p P))]
      · refine tsum_congr fun ⟨n, hn⟩ => Set.indicator_of_mem hn _
      · intro n hsupp; simp only [Function.mem_support, ne_eq] at hsupp
        by_contra hnot; rw [Set.indicator_of_notMem hnot] at hsupp; exact hsupp rfl
    rw [h1, h2]
    let toSub : {km : ℕ × ℕ // km.2 ∈ smoothPrimeSet P} →
        {n : ℕ // n ∈ smoothPrimeSet (insert p P)} :=
      fun km => ⟨emb km.1, h_to_smooth km.1 km.2⟩
    exact Equiv.tsum_eq (Equiv.ofBijective toSub
      ⟨fun a b hab => Subtype.ext ((h_bij _ (h_to_smooth a.1 a.2)).unique
          ⟨a.2, rfl⟩ ⟨b.2, (congrArg Subtype.val hab).symm⟩),
       fun n => by
         obtain ⟨km, ⟨hkm, heq⟩, _⟩ := h_bij n.1 n.2; exact ⟨⟨km, hkm⟩, Subtype.ext heq⟩⟩)
      (fun n => (n.1 : ℝ) ^ (-s))

private lemma zeta_rpow_tsum_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + (s - 1)⁻¹ := by
  have h1m_neg : 1 - s < 0 := by linarith
  have h_step : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-s) ≤
      (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    intro k
    let a : ℝ := ((k + 1 : ℕ) : ℝ)
    let b : ℝ := ((k + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := by simp only [a]; positivity
    have hab : a < b := by simp only [a, b]; push_cast; linarith
    let g : ℝ → ℝ := fun t => t ^ (1 - s) / (1 - s)
    have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (t ^ (-s)) t := fun t ht => by
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - s)
        (Or.inl (lt_trans ha_pos ht.1).ne')).comp t (hasDerivAt_id' t)).div_const (1 - s)
      have hderiv_val : (1 - s) * t ^ (1 - s - 1) * 1 / (1 - s) = t ^ (-s) := by
        rw [mul_one, mul_div_cancel_left₀ _ h1m_neg.ne]; congr 1; ring
      rwa [hderiv_val] at hd
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
      (ContinuousOn.div_const ((continuousOn_id (s := Set.Icc a b)).rpow_const (p := 1 - s)
        fun _ ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne') _)
      (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    have hpow_mono : b ^ (-s) ≤ c ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
    have hba1 : b - a = 1 := by simp only [a, b]; push_cast; ring
    have h1m_eq : 1 - s = -(s - 1) := by ring
    have hgb : g b - g a = (a ^ (1 - s) - b ^ (1 - s)) / (s - 1) := by
      simp only [g, h1m_eq, div_neg]; ring
    rw [hba1, div_one, (hg_deriv c hc).deriv] at hslope
    rwa [hslope, hgb] at hpow_mono
  have h_partial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-s) ≤ (s - 1)⁻¹ := by
    intro N
    refine (Finset.sum_le_sum fun k _ => h_step k).trans ?_
    simp only [div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => ((k + 1 : ℕ) : ℝ) ^ (1 - s)) N]
    simp only [zero_add, Nat.cast_one, Real.one_rpow]
    have hN_nonneg : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith [inv_pos.mpr (show 0 < s - 1 by linarith)]
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have h_shift1 : (fun b : ℕ => ((b + 1 : ℕ) : ℝ) ^ (-s)) =
      (fun n : ℕ => (n : ℝ) ^ (-s)) ∘ (· + 1) := rfl
  rw [hsumm.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), zero_add, h_shift1,
    (hsumm.comp_injective (add_left_injective 1)).tsum_eq_zero_add]
  simp only [Function.comp_apply, zero_add, Nat.cast_one, Real.one_rpow]
  linarith [Real.tsum_le_of_sum_range_le
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h_partial]

/-- Explicit upper bound (`sign_changes_III_revision.tex`, Eq. (2)) for `\sum_p p^{-2\sigma}` on
`\sigma \in (1/2, 1)`:
`\sum_p p^{-2\sigma} \le \log((\sigma - 1/2)^{-1}) - \log(1/\sigma)`. -/
theorem prime_rpow_two_mul_tsum_le {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ)) ≤ Real.log ((σ - 1 / 2)⁻¹) - Real.log (1 / σ) := by
  refine Real.tsum_le_of_sum_le (fun _ => Real.rpow_nonneg (by positivity) _) fun P => ?_
  have hs : 1 < 2 * σ := by linarith
  have hterm : ∀ p ∈ P, (p.1 : ℝ) ^ (-(2 * σ)) ≤ Real.log ((1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹) := by
    intro p _
    have hp_lt1 : (p.1 : ℝ) ^ (-(2 * σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have hexp : 1 - (p.1 : ℝ) ^ (-(2 * σ)) ≤ Real.exp (-((p.1 : ℝ) ^ (-(2 * σ)))) := by
      linarith [Real.add_one_le_exp (-((p.1 : ℝ) ^ (-(2 * σ))))]
    have hlog := Real.log_le_log (sub_pos.mpr hp_lt1) hexp
    rw [Real.log_exp] at hlog; rw [Real.log_inv]; linarith
  have hprod_ne0 : ∀ p ∈ P, (1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹ ≠ 0 := fun p _ =>
    inv_ne_zero (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast p.2.one_lt) (by linarith))).ne'
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹ :=
    Finset.prod_pos fun p _ => inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast p.2.one_lt) (by linarith)))
  obtain ⟨hP_summ, hP_prod⟩ := smoothPrimeSet_euler_product P hs
  have hzeta_summ : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) :=
    Real.summable_nat_rpow.mpr (show -(2 * σ) < -1 by linarith)
  have hP_le_zeta : ∏ p ∈ P, (1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹ ≤ 1 + (2 * σ - 1)⁻¹ := by
    rw [hP_prod]
    exact (Summable.tsum_le_tsum
      (fun n => by
        by_cases hn : n ∈ smoothPrimeSet P <;> simp [hn, Real.rpow_nonneg (Nat.cast_nonneg _) _])
      hP_summ hzeta_summ).trans (zeta_rpow_tsum_le hs)
  have hzeta_eq : 1 + (2 * σ - 1)⁻¹ = (σ - 1 / 2)⁻¹ / (1 / σ) := by
    have h2σ : 2 * σ - 1 = 2 * (σ - 1 / 2) := by ring
    have hσ_sub : σ - 1 / 2 ≠ 0 := by linarith
    rw [one_div σ, div_inv_eq_mul, h2σ, mul_inv]
    have hinv_cancel : (σ - 1 / 2)⁻¹ * (σ - 1 / 2) = 1 := inv_mul_cancel₀ hσ_sub
    linear_combination -hinv_cancel
  have hP_le_ratio : ∏ p ∈ P, (1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹ ≤ (σ - 1 / 2)⁻¹ / (1 / σ) := by
    linarith
  have hsum_le_log : ∑ p ∈ P, (p.1 : ℝ) ^ (-(2 * σ)) ≤
      Real.log (∏ p ∈ P, (1 - (p.1 : ℝ) ^ (-(2 * σ)))⁻¹) := by
    rw [Real.log_prod hprod_ne0]; exact Finset.sum_le_sum hterm
  exact hsum_le_log.trans ((Real.log_le_log hprod_pos hP_le_ratio).trans_eq
    (Real.log_div (inv_ne_zero (by linarith)) (one_div_ne_zero (by linarith))))

private noncomputable def primePartialSum {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ)
    (P : Finset Nat.Primes) (ω : Ω) : ℝ := ∑ p ∈ P, f p.1 ω / (p.1 : ℝ) ^ σ

private noncomputable def primeVar (σ : ℝ) (p : Nat.Primes) : ℝ≥0 :=
  ⟨(p.1 : ℝ) ^ (-(2 * σ)), Real.rpow_nonneg (Nat.cast_nonneg p.1) _⟩

private lemma hasSubgaussianMGF_primePartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    (σ : ℝ) (P : Finset Nat.Primes) :
    HasSubgaussianMGF (primePartialSum f σ P) (∑ p ∈ P, primeVar σ p) μ := by
  have hterm : ∀ p ∈ P, HasSubgaussianMGF (fun ω => (p.1 : ℝ) ^ (-σ) * f p.1 ω)
      (primeVar σ p) μ := by
    intro p _
    have h1 := (hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hf.hasLaw_prime p.2)).const_mul
      ((p.1 : ℝ) ^ (-σ))
    have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
    convert h1 using 1
    ext
    simp only [primeVar, ← Real.rpow_natCast ((p.1 : ℝ) ^ (-σ)) 2,
      ← Real.rpow_mul hp_nn, Nat.cast_ofNat]
    change (p.1 : ℝ) ^ (-(2 * σ)) = (p.1 : ℝ) ^ (-σ * 2) * 1
    rw [mul_one]; congr 1; ring
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hf.prime_indep.comp (fun p x => (p.1 : ℝ) ^ (-σ) * x)
      (fun _ => measurable_const.mul measurable_id)) hterm
  have hfn : (fun ω => ∑ p ∈ P, ((fun x => (p.1 : ℝ) ^ (-σ) * x) ∘ f p.1) ω) =
      primePartialSum f σ P := by
    ext ω
    simp only [primePartialSum, Function.comp_apply, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rwa [hfn] at hsum

private lemma hoeffding_lam_lim {P : ℝ≥0∞} {lam V : ℝ} (hlam : 0 < lam)
    (h_delta : ∀ δ : ℝ, 0 < δ → δ < lam → P ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / V))) :
    P ≤ ENNReal.ofReal (Real.exp (-lam ^ 2 / V)) := by
  obtain ⟨δseq, hδ_pos, hδ_lt, hδ_tendsto⟩ := tendsto_left_approx hlam
  have hR_tendsto := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (((hδ_tendsto.pow 2).neg).div_const V))
  exact ge_of_tendsto' hR_tendsto fun j => h_delta (δseq j) (hδ_pos j) (hδ_lt j)

private lemma union_two_exp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E E1 E2 : Set Ω} {x : ℝ} (hsub : E ⊆ E1 ∪ E2)
    (h1 : μ E1 ≤ ENNReal.ofReal (Real.exp x)) (h2 : μ E2 ≤ ENNReal.ofReal (Real.exp x)) :
    μ E ≤ ENNReal.ofReal (2 * Real.exp x) := by
  calc μ E ≤ μ (E1 ∪ E2) := measure_mono hsub
    _ ≤ μ E1 + μ E2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp x) + ENNReal.ofReal (Real.exp x) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp x) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

private lemma signed_diff_le {s : ℝ} (hs : s = 1 ∨ s = -1) (a b : ℝ) : s * a - s * b ≤ |a - b| := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  calc s * a - s * b = s * (a - b) := by ring
    _ ≤ |s * (a - b)| := le_abs_self _
    _ = |a - b| := by rw [abs_mul, hs_abs, one_mul]

private lemma hoeffding_primePartialSum_signed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ δ : ℝ} (hσ : 1 / 2 < σ) (hδ : 0 < δ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (P : Finset Nat.Primes) :
    μ {ω | δ ≤ s * primePartialSum f σ P ω} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
  set V_P : ℝ := ∑ p ∈ P, (p.1 : ℝ) ^ (-(2 * σ))
  have hVP_nonneg : 0 ≤ V_P := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases eq_or_lt_of_le hVP_nonneg with hVP0 | hVP_pos
  · have hP_empty : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) _).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hVP0.symm p hp)
    subst hP_empty
    have hempty : {ω | δ ≤ s * primePartialSum f σ ∅ ω} = ∅ := by
      ext ω; simp [primePartialSum, not_le.mpr hδ]
    simp [hempty]
  · have hsub : HasSubgaussianMGF (fun ω => s * primePartialSum f σ P ω)
        (∑ p ∈ P, primeVar σ p) μ := by
      rcases hs with rfl | rfl
      · simpa using hasSubgaussianMGF_primePartialSum hf σ P
      · have h1 := (hasSubgaussianMGF_primePartialSum hf σ P).neg
        have hfn : -primePartialSum f σ P = fun ω => -1 * primePartialSum f σ P ω := by
          ext ω; simp
        rwa [hfn] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | δ ≤ s * primePartialSum f σ P ω})]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoe : ((∑ p ∈ P, primeVar σ p : ℝ≥0) : ℝ) = V_P := by rw [NNReal.coe_sum]; rfl
    have hreal : (μ {ω | δ ≤ s * primePartialSum f σ P ω}).toReal ≤
        Real.exp (-δ ^ 2 / (2 * V_P)) := by
      have h := hsub.measure_ge_le hδ.le; rw [hcoe] at h; simpa [Measure.real] using h
    refine hreal.trans (Real.exp_le_exp.mpr ?_)
    have hVP_le : V_P ≤ ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ)) :=
      (prime_rpow_two_mul_summable hσ).sum_le_tsum P
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)

private lemma hoeffding_iUnion_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ δ : ℝ} (hσ : 1 / 2 < σ) (hδ0 : 0 < δ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    μ (⋃ m : ℕ, ⋂ k ≥ m,
        {ω | δ ≤ s * primePartialSum f σ ((Finset.Iic k).subtype Nat.Prime) ω}) ≤
      ENNReal.ofReal (Real.exp (-δ ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
  let Pseq : ℕ → Finset Nat.Primes := fun k => (Finset.Iic k).subtype Nat.Prime
  let A : ℕ → Set Ω := fun m => ⋂ k ≥ m, {ω | δ ≤ s * primePartialSum f σ (Pseq k) ω}
  have hA_mono : Monotone A := fun _ _ hm _ hω =>
    Set.mem_iInter₂.mpr fun k hk => Set.mem_iInter₂.mp hω k (le_trans hm hk)
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop hA_mono) fun m =>
    (measure_mono fun ω hω => Set.mem_iInter₂.mp hω m le_rfl).trans
      (hoeffding_primePartialSum_signed hf hσ hδ0 s hs (Pseq m))

private lemma hoeffding_primePartialSum_tendsto_signed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ lam : ℝ} (hσ : 1 / 2 < σ) (hlam : 0 < lam) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ s * L} ≤
      ENNReal.ofReal (Real.exp (-lam ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
  let Pseq : ℕ → Finset Nat.Primes := fun k => (Finset.Iic k).subtype Nat.Prime
  refine hoeffding_lam_lim hlam fun δ hδ0 hδ_lt => ?_
  have hsub : {ω | ∃ L : ℝ, Tendsto (fun k : ℕ => primePartialSum f σ (Pseq k) ω) atTop (𝓝 L) ∧
        lam ≤ s * L} ⊆
      ⋃ m : ℕ, ⋂ k ≥ m, {ω | δ ≤ s * primePartialSum f σ (Pseq k) ω} := by
    rintro ω ⟨L, hL, hlam_L⟩
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨m, hm⟩ := hL (lam - δ) (by linarith)
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iInter₂.mpr fun k hk => ?_⟩
    have hdist : |L - primePartialSum f σ (Pseq k) ω| < lam - δ := by
      have := hm k hk; rwa [Real.dist_eq, abs_sub_comm] at this
    have hdiff := signed_diff_le hs L (primePartialSum f σ (Pseq k) ω)
    change δ ≤ s * primePartialSum f σ (Pseq k) ω
    linarith
  exact (measure_mono hsub).trans (hoeffding_iUnion_seq hf hσ hδ0 s hs)

/-- **Lemma 2.2** (`sign_changes_III_revision.tex`, Section 2.5): upper tail bound via
Hoeffding's sub-Gaussian inequality for the almost-sure limit `L` of the prime partial sums
`\sum_{p \le k} f(p) p^{-\sigma}` on `\sigma \in (1/2, 1)`. -/
theorem lemma_hoeffding {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ lam : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hlam : 0 < lam) :
    μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ L} ≤
      ENNReal.ofReal (Real.exp (-lam ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) ∧
    μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ L} ≤
      ENNReal.ofReal (Real.exp (-lam ^ 2 / (2 * Real.log ((σ - 1 / 2)⁻¹)))) := by
  have hfirst : μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ L} ≤
      ENNReal.ofReal (Real.exp (-lam ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
    simpa using hoeffding_primePartialSum_tendsto_signed hf hσ hlam 1 (Or.inl rfl)
  refine ⟨hfirst, hfirst.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))⟩
  set V_all : ℝ := ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))
  have hVall_le : V_all ≤ Real.log ((σ - 1 / 2)⁻¹) := by
    have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div (by linarith) hσ1)
    linarith [prime_rpow_two_mul_tsum_le hσ hσ1]
  have hVall_pos : 0 < V_all := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _)
    ((prime_rpow_two_mul_summable hσ).le_tsum ⟨2, Nat.prime_two⟩
      (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg lam) (by linarith) (by linarith)

/-- Lower-tail Hoeffding bound (Lemma 2.2) for the almost-sure limit `L` of the prime
partial sums `\sum_{p \le k} f(p) p^{-\sigma}` for `\sigma > 1/2`. -/
theorem lemma_hoeffding_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ lam : ℝ} (hσ : 1 / 2 < σ) (hlam : 0 < lam) :
    μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ -L} ≤
      ENNReal.ofReal (Real.exp (-lam ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
  simpa using hoeffding_primePartialSum_tendsto_signed hf hσ hlam (-1) (Or.inr rfl)

/-- Two-sided Hoeffding tail bound (Lemma 2.2) for the almost-sure limit `L` of the prime
partial sums `\sum_{p \le k} f(p) p^{-\sigma}` for `\sigma > 1/2`. -/
theorem lemma_hoeffding_abs_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {σ lam : ℝ} (hσ : 1 / 2 < σ) (hlam : 0 < lam) :
    μ {ω | ∃ L : ℝ,
        Tendsto (fun k : ℕ => ∑ p ∈ (Finset.Iic k).subtype Nat.Prime, f p.1 ω / (p.1 : ℝ) ^ σ)
          atTop (𝓝 L) ∧ lam ≤ |L|} ≤
      ENNReal.ofReal (2 * Real.exp (-lam ^ 2 /
        (2 * ∑' p : Nat.Primes, (p.1 : ℝ) ^ (-(2 * σ))))) := by
  refine union_two_exp_bound ?_
    (by simpa using hoeffding_primePartialSum_tendsto_signed hf hσ hlam 1 (Or.inl rfl))
    (by simpa using hoeffding_primePartialSum_tendsto_signed hf hσ hlam (-1) (Or.inr rfl))
  rintro ω ⟨L, hL, hlam_L⟩
  rcases le_total 0 L with h0 | h0
  · left; refine ⟨L, hL, ?_⟩; rwa [abs_of_nonneg h0] at hlam_L
  · right; refine ⟨L, hL, ?_⟩; rwa [abs_of_nonpos h0] at hlam_L

end Hoeffding

end Papers.arxiv_2408_15589
end

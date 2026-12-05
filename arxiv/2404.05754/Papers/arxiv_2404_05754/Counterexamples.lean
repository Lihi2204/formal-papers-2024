module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "Existence and
   approximation of fixed points of enriched contractions in quasi-Banach spaces",
   arXiv:2404.05754 (v1), https://arxiv.org/abs/2404.05754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05754.AsymptoticAndMaia
public import Papers.arxiv_2404_05754.Examples

import Mathlib.Analysis.PSeries

/-!
# Counterexamples Supporting Statement Discrepancy Notes

Compiling Lean 4 counterexamples on genuine carriers backing each item in
`README.md#formalization-notes` for Vasile Berinde, *"Existence and approximation of fixed
points of enriched contractions in quasi-Banach spaces"*, `arXiv:2404.05754v1`.

## Main declarations

* `Papers.arxiv_2404_05754.harmonicInvSqSeq`,
  `Papers.arxiv_2404_05754.summable_norm_harmonicInvSqSeq`,
  `Papers.arxiv_2404_05754.not_exists_quasiTendsto_sum_harmonicInvSqSeq`: in Tychonoff's
  `2`-quasi-Banach space `EllHalfSeq` ($\ell_{1/2}$), `x_n = (n + 1)⁻² • e_n` satisfies
  `Summable (fun n ↦ ‖x_n‖)` yet its partial sums do not converge in `EllHalfSeq`
  (`main.tex:209-217`, where the weight `C ^ n` from `main.tex:229` was omitted in the statement).
* `Papers.arxiv_2404_05754.not_mapsTo_example1_box_reflectionPlane`: on `E = [1/2, 2]^2`,
  `reflectionPlane (2, 2) = (-1, -1) ∉ E`, so `T(x, y) = (1 - x, 1 - y)` does not map `E` into `E`
  (`main.tex:391`).
* `Papers.arxiv_2404_05754.not_isPicardOperator_one_sub`: on `ℝ` with standard norm and
  `T(x) = 1 - x` (`(1/2, 1/2)`-enriched contraction), all hypotheses of Theorem 7 (`\label{th5}`,
  `main.tex:502-514`) hold, yet `T` itself is not a Picard operator since `T^[n] 0` oscillates
  between
  `0` and `1`, whereas `averagedMap (2 / 3) T` is a Picard operator.

## Source correspondence

* `main.tex:209-217`: `harmonicInvSqSeq`, `summable_norm_harmonicInvSqSeq`,
  `not_exists_quasiTendsto_sum_harmonicInvSqSeq`.
* `main.tex:391`: `not_mapsTo_example1_box_reflectionPlane`.
* `\label{th5}` (`main.tex:502-514`): `not_isPicardOperator_one_sub`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2404_05754

/-! ### Discrepancy 1: Unweighted Series Hypothesis in Completeness Theorem (`main.tex:209-217`) -/

/-- Sequence `x_n = ((n + 1 : ℝ) ^ 2)⁻¹ • e_n` in Tychonoff's `2`-quasi-Banach space
`EllHalfSeq` (`main.tex:209-217`). -/
noncomputable def harmonicInvSqSeq (n : ℕ) : EllHalfSeq :=
  ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) • EllHalfSeq.single n

theorem harmonicInvSqSeq_def (n : ℕ) :
    harmonicInvSqSeq n = ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) • EllHalfSeq.single n := rfl

@[simp]
theorem norm_harmonicInvSqSeq (n : ℕ) :
    ‖harmonicInvSqSeq n‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [harmonicInvSqSeq_def, isQuasiNorm_ellHalfSeq.norm_smul, EllHalfSeq.norm_single, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- `∑' n, ‖harmonicInvSqSeq n‖ < ∞` (`main.tex:211`). -/
theorem summable_norm_harmonicInvSqSeq : Summable (fun n : ℕ ↦ ‖harmonicInvSqSeq n‖) := by
  simp only [norm_harmonicInvSqSeq]
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n ↦ ?_
  push_cast
  ring

private lemma sum_harmonicInvSqSeq_apply_of_le {N k : ℕ} (hNk : N ≤ k) :
    (∑ n ∈ Finset.range N, harmonicInvSqSeq n).toFun k = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, EllHalfSeq.add_apply, ih (by omega), zero_add,
      harmonicInvSqSeq_def, EllHalfSeq.smul_apply, EllHalfSeq.single_apply]
    simp [show k ≠ N by omega]

private lemma sum_harmonicInvSqSeq_apply {N k : ℕ} (hk : k < N) :
    (∑ n ∈ Finset.range N, harmonicInvSqSeq n).toFun k = 1 / ((k : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ, EllHalfSeq.add_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [ih hlt, harmonicInvSqSeq_def, EllHalfSeq.smul_apply, EllHalfSeq.single_apply]
      simp [hlt.ne]
    · rw [sum_harmonicInvSqSeq_apply_of_le le_rfl, zero_add,
        harmonicInvSqSeq_def, EllHalfSeq.smul_apply, EllHalfSeq.single_apply]
      simp

/-- Counterexample to the unweighted statement at `main.tex:209-217`: although `EllHalfSeq` is
a `2`-quasi-Banach space (`isQuasiNorm_ellHalfSeq`, `isQuasiComplete_ellHalfSeq`) and
`Summable (fun n ↦ ‖harmonicInvSqSeq n‖)`, the partial sums do not converge in `EllHalfSeq`
because `∑' k, √|(k + 1)⁻²| = ∑' k, (k + 1)⁻¹ = ∞`. -/
theorem not_exists_quasiTendsto_sum_harmonicInvSqSeq :
    ¬ ∃ s : EllHalfSeq,
      NormedSpace.QuasiTendsto (fun N ↦ ∑ n ∈ Finset.range N, harmonicInvSqSeq n) s := by
  rintro ⟨s, hs⟩
  have hcoord : ∀ k : ℕ, s.toFun k = 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have htend_s : Filter.Tendsto
        (fun N ↦ (∑ n ∈ Finset.range N, harmonicInvSqSeq n).toFun k)
        Filter.atTop (𝓝 (s.toFun k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := (isQuasiNorm_ellHalfSeq.quasiTendsto_iff_forall_lt.mp hs) ε hε
      refine ⟨M, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, ← EllHalfSeq.sub_apply]
      exact (EllHalfSeq.abs_apply_le_norm _ k).trans_lt (hM N hN)
    have htend_c : Filter.Tendsto
        (fun N ↦ (∑ n ∈ Finset.range N, harmonicInvSqSeq n).toFun k) Filter.atTop
        (𝓝 (1 / ((k : ℝ) + 1) ^ 2)) :=
      tendsto_atTop_of_eventually_const fun N hN ↦ sum_harmonicInvSqSeq_apply (Nat.lt_of_succ_le hN)
    exact tendsto_nhds_unique htend_s htend_c
  have hsqrt : (fun k : ℕ ↦ Real.sqrt |s.toFun k|) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    ext k
    rw [hcoord k, abs_of_pos (by positivity), one_div, Real.sqrt_inv,
      Real.sqrt_sq (by positivity), one_div]
  have hsum_harm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    rw [← hsqrt]; exact s.summable_sqrt
  have hnot : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    have h1 := (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).not.mpr
      Real.not_summable_natCast_inv
    simpa [one_div, Nat.cast_add, Nat.cast_one] using h1
  exact hnot hsum_harm

/-! ### Discrepancy 2: Self-Mapping Domain `[1/2, 2]^2` in Example 1 (`main.tex:391`) -/

/-- Counterexample to `T : [1/2, 2]^2 → [1/2, 2]^2` at `main.tex:391`: `(2, 2) ∈ [1/2, 2]^2`,
yet `reflectionPlane (2, 2) = (-1, -1) ∉ [1/2, 2]^2`. -/
theorem not_mapsTo_example1_box_reflectionPlane :
    ¬ Set.MapsTo reflectionPlane
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2)
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2) := by
  intro h
  have hmem : ((2 : ℝ), (2 : ℝ)) ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have himg := h hmem
  simp only [reflectionPlane_apply, Set.mem_prod, Set.mem_Icc] at himg
  linarith [himg.1.1]

/-! ### Discrepancy 3: Picard vs. Krasnoselskij Iteration in Theorem 7 -/

private lemma one_sub_iterate_even (k : ℕ) : (fun x : ℝ ↦ 1 - x)^[2 * k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    norm_num

private lemma one_sub_iterate_odd (k : ℕ) : (fun x : ℝ ↦ 1 - x)^[2 * k + 1] 0 = 1 := by
  rw [Function.iterate_succ_apply', one_sub_iterate_even k]
  norm_num

/-- Counterexample to `"Then T is a Picard operator"` in Theorem 7 (`\label{th5}`,
`main.tex:502-514`): on `ℝ` with standard norm `‖·‖_d = ‖·‖_ρ = |·|`, `T(x) = 1 - x` is a
`(1/2, 1/2)`-enriched contraction satisfying all hypotheses (i)-(iv), yet `T` itself is not a
Picard operator since `T^[n] 0` alternates between `0` and `1` (`main.tex:513`), whereas
`averagedMap (2 / 3) T` is a Picard operator. -/
theorem not_isPicardOperator_one_sub :
    IsEnrichedContractionWith (1 / 2 : ℝ) (1 / 2 : ℝ) (fun x : ℝ ↦ 1 - x) ∧
      ¬ IsPicardOperator (fun x : ℝ ↦ 1 - x) ∧
      IsPicardOperator (averagedMap (2 / 3 : ℝ) (fun x : ℝ ↦ 1 - x)) := by
  have henriched : IsEnrichedContractionWith (1 / 2 : ℝ) (1 / 2 : ℝ) (fun x : ℝ ↦ 1 - x) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
    have hid : (1 / 2 : ℝ) • (x - y) + (1 - x) - (1 - y) = -(1 / 2 : ℝ) * (x - y) := by
      simp only [smul_eq_mul]; ring
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨henriched, ?_, ?_⟩
  · rintro ⟨p, hfix, hconv⟩
    have hp_mem : (1 / 2 : ℝ) ∈ Function.fixedPoints (fun x : ℝ ↦ 1 - x) := by
      simp [Function.IsFixedPt]; norm_num
    rw [hfix, Set.mem_singleton_iff] at hp_mem
    subst hp_mem
    have h0 := hconv 0
    rw [Metric.tendsto_atTop] at h0
    obtain ⟨N, hN⟩ := h0 (1 / 4) (by norm_num)
    have heven := hN (2 * N) (by omega)
    rw [one_sub_iterate_even N, Real.dist_eq] at heven
    norm_num at heven
  · have hX := NormedSpace.IsQuasiNorm.ofNormedSpace ℝ ℝ
    have hcomp := (NormedSpace.isQuasiComplete_iff_completeSpace ℝ).mp inferInstance
    have hlam_eq : (1 / ((1 / 2 : ℝ) + 1) : ℝ) = 2 / 3 := by norm_num
    have hlam_ne : (2 / 3 : ℝ) ≠ 0 := by norm_num
    refine ⟨henriched.fixedPoint hX hcomp, ?_, fun x₀ ↦ ?_⟩
    · rw [fixedPoints_averagedMap_eq hlam_ne]
      exact henriched.fixedPoints_eq_singleton hX hcomp
    · have hq := henriched.quasiTendsto_krasnoselskijIter hX hcomp x₀
      rw [hlam_eq] at hq
      exact NormedSpace.quasiTendsto_iff_tendsto_normed.mp hq

end Papers.arxiv_2404_05754

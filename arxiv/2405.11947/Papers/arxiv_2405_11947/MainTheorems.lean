module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.CurveExtrema

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Extremal Theorems, Corollaries, and Convergence (`arXiv:2405.11947`)

Formalizes Theorem 1 (all five parameter regimes and attainments, plus unboundedness below for
`α < 0`), its AM–GM interpolation and `P_r^r` substitution corollaries, Theorem 2 (strict
monotonicity and convergence of `ω₁..ω₄`), and concrete non-vacuity witnesses for
*The extremal values of the ratio of differences of power mean, arithmetic mean, and geometric mean*
(`arXiv:2405.11947`, `impan-article-2020Train.tex`). All
declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_11947.theorem1_part1`..`theorem1_part5`,
  `Papers.arxiv_2405_11947.theorem1_part1_sharp`..`theorem1_part5_sharp`,
  `Papers.arxiv_2405_11947.theorem1_part1_unbounded_below`:
  Theorem 1 across all five regimes of `(n, α)` (`2 < n`) with attainment and unboundedness.
- `Papers.arxiv_2405_11947.am_gm_interpolation_part4`,
  `Papers.arxiv_2405_11947.am_gm_interpolation_part4_best`,
  `Papers.arxiv_2405_11947.line504_literal_counterexample`:
  AM–GM interpolation inequalities, best-constant optimality, and counterexample to the prose
  omission of `0 < α` on line 504.
- `Papers.arxiv_2405_11947.rpow_ratio_eq_meanRatio`,
  `Papers.arxiv_2405_11947.theorem1_rpow_ratio`,
  `Papers.arxiv_2405_11947.am_gm_rpow_interpolation_part4`:
  substitution corollaries for `(P_r^r - G_n^r) / (A_n^r - G_n^r)` (`r = 1 / α`) and `P_r^r`.
- `Papers.arxiv_2405_11947.theorem2_part1_strictMono`, `theorem2_part2_strictAnti`,
  `theorem2_part3_strictMono`, `theorem2_part4_strictAnti`,
  `Papers.arxiv_2405_11947.theorem2_part1_tendsto`, `theorem2_part2_tendsto`:
  Theorem 2 monotonicity and asymptotic convergence of `ω₁..ω₄` as `n → ∞`.
- `Papers.arxiv_2405_11947.witness_*`: concrete tuples inhabiting all parameter regimes.

## Source correspondence & errata

- `impan-article-2020Train.tex`, Section 3 (lines 482–538).
- Erratum: Line 504 omits `0 <` in the second branch of the Part 4 corollary (`α ≤ 1/2` instead
  of `0 < α ≤ 1/2` from Theorem 1(4) at line 498); `line504_literal_counterexample` refutes the
  literal statement at `(n, α) = (3, -1)` and `am_gm_interpolation_part4` proves the repaired
  `0 < α` statement.
-/

public section

open Filter Finset PaperLib Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2405_11947

/-! ### 1. Simplex scaling and Theorem 1 (`2 < n`) -/

private lemma div_sub_one_antitone {u v : ℝ} (huv : u ≤ v) (hreg : v < 1 ∨ 1 < u) :
    v / (v - 1) ≤ u / (u - 1) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr (hreg.elim (fun h ↦ (hlt.trans h).ne) fun h ↦ h.ne')
    have h2 : v - 1 ≠ 0 := sub_ne_zero.mpr (hreg.elim (fun h ↦ h.ne) fun h ↦ (h.trans hlt).ne')
    rw [← sub_nonneg, show u / (u - 1) - v / (v - 1) = (v - u) / ((u - 1) * (v - 1)) by
      field_simp [h1, h2]; ring]
    exact div_nonneg (sub_nonneg.mpr hlt.le)
      (hreg.elim (fun _ ↦ by nlinarith) fun _ ↦ by nlinarith)

private lemma scale_to_unitSimplex {n : ℕ} (hn : 0 < n) (α : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx_ne : ∃ i j, x i ≠ x j) :
    ∃ y ∈ Optimization.unitSimplex (Fin n),
      (∀ i, 0 < x i → 0 < y i) ∧ (∃ i j, y i ≠ y j) ∧ meanRatio α hn y = meanRatio α hn x := by
  have hex_pos : ∃ k, 0 < x k := by
    rcases hx_ne with ⟨i, j, hij⟩
    by_cases hi : x i = 0
    · exact ⟨j, lt_of_le_of_ne (hx j) fun hj ↦ hij (hi.trans hj)⟩
    · exact ⟨i, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
  obtain ⟨k, hk⟩ := hex_pos
  set S : ℝ := ∑ i : Fin n, x i
  have hS : 0 < S := Finset.sum_pos' (fun i _ ↦ hx i) ⟨k, Finset.mem_univ k, hk⟩
  refine ⟨fun i ↦ S⁻¹ * x i, Optimization.mem_unitSimplex_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_pos.mpr hS).le (hx i), ?_⟩,
    fun i hi ↦ mul_pos (inv_pos.mpr hS) hi, ?_, meanRatio_smul α hn (inv_pos.mpr hS) hx⟩
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'
  · rcases hx_ne with ⟨i, j, hij⟩
    exact ⟨i, j, fun h ↦ hij (mul_left_cancel₀ (inv_pos.mpr hS).ne' h)⟩

private lemma meanRatio_eq_qFun_div {n : ℕ} (hn : 1 < n) {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {y : Fin n → ℝ} (hy_mem : y ∈ Optimization.unitSimplex (Fin n)) (hy_ne : ∃ i j, y i ≠ y j)
    (hy_pos : α < 0 → ∀ i, 0 < y i) :
    meanRatio α (Nat.zero_lt_of_lt hn) y =
      qFun (1 / α) (Nat.zero_lt_of_lt hn) y / (qFun (1 / α) (Nat.zero_lt_of_lt hn) y - 1) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hr0 : (1 / α : ℝ) ≠ 0 := one_div_ne_zero hα0
  have hr1 : (1 / α : ℝ) ≠ 1 := fun h ↦ hα1 (by rwa [one_div, inv_eq_one] at h)
  have hPG : Real.powerMean ((1 / (1 / α) : ℝ) : EReal) hn₀ y ≠ geomMean hn₀ y := by
    rw [one_div_one_div, geomMean_apply]
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · exact (Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hneg) hn₀
        (hy_pos hneg) hy_ne).ne
    · exact (powerMean_lt_of_nonneg_of_pos_right hpos hpos hn₀
        (Optimization.mem_unitSimplex_iff.mp hy_mem).1 hy_ne).ne'
  have h := (meanRatio_eq_qFun hr0 hr1 hn₀ hy_mem hy_ne hPG).2.2
  rwa [one_div_one_div] at h

private lemma twoPointTuple_witness_props {n : ℕ} (hn : 1 < n) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ((n : ℝ) - 1)⁻¹) (ht_ne : t ≠ (n : ℝ)⁻¹)
    (ht_pos : α < 0 → 0 < t ∧ t < ((n : ℝ) - 1)⁻¹) :
    (∀ i, 0 ≤ twoPointTuple n t i) ∧
      (∃ i j, twoPointTuple n t i ≠ twoPointTuple n t j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) (twoPointTuple n t) =
        fCurve n (1 / α) t / (fCurve n (1 / α) t - 1) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hmem : twoPointTuple n t ∈ Optimization.unitSimplex (Fin n) :=
    twoPointTuple_mem_unitSimplex hn ht0 ht1
  have hne : ∃ i j, twoPointTuple n t i ≠ twoPointTuple n t j := by
    by_contra hcon; push Not at hcon
    have hconst : ∀ i, twoPointTuple n t i = (n : ℝ)⁻¹ := by
      have hc : ∑ _i : Fin n, twoPointTuple n t ⟨0, hn₀⟩ = 1 :=
        (Optimization.mem_unitSimplex_iff.mp hmem).2 ▸
          Finset.sum_congr rfl fun i _ ↦ hcon ⟨0, hn₀⟩ i
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hc
      exact fun i ↦ (hcon i ⟨0, hn₀⟩).trans (eq_inv_of_mul_eq_one_right hc)
    exact ht_ne ((twoPointTuple_eq_const_iff hn t).mp hconst)
  have hmr := meanRatio_eq_qFun_div hn hα0 hα1 hmem hne fun hneg ↦
    twoPointTuple_pos hn (ht_pos hneg).1 (ht_pos hneg).2
  rw [qFun_twoPointTuple_eq_fCurve hn (one_div_ne_zero hα0) t] at hmr
  exact ⟨(Optimization.mem_unitSimplex_iff.mp hmem).1, hne, hmr⟩

/-- **Theorem 1, Part 1** (`α < 0`, `2 < n`): for all positive nonconstant `x : Fin n → ℝ`,
`meanRatio α hn x ≤ omega1 n α`. -/
theorem theorem1_part1 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    meanRatio α (Nat.zero_lt_of_lt hn) x ≤ omega1 n α := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨y, hy_mem, hy_pos_imp, hy_ne, hmr_eq⟩ :=
    scale_to_unitSimplex hn₀ α (fun i ↦ (hx i).le) hx_ne
  have hy_pos : ∀ i, 0 < y i := fun i ↦ hy_pos_imp i (hx i)
  have hr_neg : 1 / α < 0 := one_div_neg.mpr hα
  obtain ⟨t₀, ht₀, _, ht₀_min⟩ := qFun_min_on_unitSimplex_attained_by_fCurve_neg hr_neg hn
  obtain ⟨_, _, _, _, _, hnu_min⟩ := nu1_attained hn hα
  have hnu_le : nu1 n α ≤ qFun (1 / α) hn₀ y :=
    (hnu_min t₀ (Set.Ioo_subset_Icc_self ht₀)).trans (ht₀_min y hy_mem)
  have hq_lt1 : qFun (1 / α) hn₀ y < 1 := (qFun_lt_one_of_pos hr_neg hn₁ hy_mem hy_pos).2
  rw [← hmr_eq, meanRatio_eq_qFun_div hn₁ hα.ne (by linarith) hy_mem hy_ne (fun _ ↦ hy_pos),
    omega1_def]
  exact div_sub_one_antitone hnu_le (.inl hq_lt1)

/-- Sharpness of **Theorem 1, Part 1**: `omega1 n α` is attained by a positive nonconstant
tuple (`α < 0`, `2 < n`). -/
theorem theorem1_part1_sharp {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = omega1 n α := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hinv := inv_mem_Ioo hn₁
  obtain ⟨c₁, hc₁, hfc₁, _, _, _⟩ := nu1_attained hn hα
  have hc₁_oo : c₁ ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ := ⟨hinv.1.trans hc₁.1, hc₁.2⟩
  have hprops := twoPointTuple_witness_props hn₁ hα.ne (by linarith) hc₁_oo.1.le hc₁_oo.2.le
    hc₁.1.ne' (fun _ ↦ hc₁_oo)
  refine ⟨twoPointTuple n c₁, twoPointTuple_pos hn₁ hc₁_oo.1 hc₁_oo.2, hprops.2.1, ?_⟩
  rw [hprops.2.2, hfc₁, omega1_def]

/-- Unboundedness below in **Theorem 1, Part 1** (`α < 0`, `2 < n`): `meanRatio α hn` is
unbounded below on positive nonconstant tuples. -/
theorem theorem1_part1_unbounded_below {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) (M : ℝ) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x < M := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨x, _, hx_pos, hx_lt⟩ := exists_meanRatio_lt hα hn₁ (min M 0)
  have hx_ne : ∃ i j, x i ≠ x j := by
    by_contra hcon; push Not at hcon
    have hc : x = fun _ ↦ x ⟨0, hn₀⟩ := funext fun i ↦ hcon i ⟨0, hn₀⟩
    have h0 : meanRatio α hn₀ x = 0 := by
      rw [hc, meanRatio_apply, arithMean_apply, geomMean_apply,
        Real.powerMean_const _ hn₀ (hx_pos ⟨0, hn₀⟩).le,
        Real.powerMean_const _ hn₀ (hx_pos ⟨0, hn₀⟩).le, sub_self, zero_div]
    linarith [min_le_right M 0]
  exact ⟨x, hx_pos, hx_ne, hx_lt.trans_le (min_le_left M 0)⟩

/-- **Theorem 1, Part 2** (`1 < α`, `2 < n`): for all nonnegative nonconstant `x : Fin n → ℝ`,
`omega2 n α ≤ meanRatio α hn x ≤ (n / (n - 1)) ^ (1 / α - 1)`. -/
theorem theorem1_part2 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : ∃ i j, x i ≠ x j) :
    omega2 n α ≤ meanRatio α (Nat.zero_lt_of_lt hn) x ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα0; have hr1 : 1 / α < 1 := (div_lt_one hα0).mpr hα
  obtain ⟨y, hy_mem, _, hy_ne, hmr_eq⟩ := scale_to_unitSimplex hn₀ α hx hx_ne
  obtain ⟨t_min, ht_min, t_max, ht_max, hbounds⟩ :=
    qFun_bounds_on_unitSimplex_by_fCurve_pos hr0 hr1.ne hn
  obtain ⟨_, _, _, _, hnu_neg, _, hf_bounds⟩ := nu2_attained hn hα
  have hq_low : fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ ≤ qFun (1 / α) hn₀ y :=
    (hf_bounds t_min ht_min).1.trans (hbounds y hy_mem).1
  have hq_high : qFun (1 / α) hn₀ y ≤ nu2 n α :=
    (hbounds y hy_mem).2.trans (hf_bounds t_max ht_max).2
  have hq_lt1 : qFun (1 / α) hn₀ y < 1 := hq_high.trans_lt (hnu_neg.trans zero_lt_one)
  rw [← hmr_eq, meanRatio_eq_qFun_div hn₁ hα0.ne' hα.ne' hy_mem hy_ne (fun h ↦ absurd h hα0.not_gt),
    omega2_def, ← fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne]
  exact ⟨div_sub_one_antitone hq_high (.inl (hnu_neg.trans zero_lt_one)),
    div_sub_one_antitone hq_low (.inl hq_lt1)⟩

/-- Sharpness of **Theorem 1, Part 2**: both `omega2 n α` (with strictly positive entries) and
`(n / (n - 1)) ^ (1 / α - 1)` are attained by nonconstant tuples (`1 < α`, `2 < n`). -/
theorem theorem1_part2_sharp {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α) :
    (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = omega2 n α) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1)) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hinv := inv_mem_Ioo hn₁
  have hr0 : 0 < 1 / α := one_div_pos.mpr (zero_lt_one.trans hα)
  have hr1 : 1 / α < 1 := (div_lt_one (zero_lt_one.trans hα)).mpr hα
  obtain ⟨c₂, hc₂, hfc₂, _, _, _, _⟩ := nu2_attained hn hα
  have hc₂_oo : c₂ ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ := ⟨hc₂.1, hc₂.2.trans hinv.2⟩
  have hprops₁ := twoPointTuple_witness_props hn₁ (by linarith) hα.ne' hc₂_oo.1.le hc₂_oo.2.le
    hc₂.2.ne (fun h ↦ absurd h (by linarith))
  have hprops₂ := twoPointTuple_witness_props hn₁ (by linarith) hα.ne'
    (hinv.1.trans hinv.2).le le_rfl hinv.2.ne' (fun h ↦ absurd h (by linarith))
  refine ⟨⟨twoPointTuple n c₂, twoPointTuple_pos hn₁ hc₂_oo.1 hc₂_oo.2, hprops₁.2.1, ?_⟩,
    ⟨twoPointTuple n ((n : ℝ) - 1)⁻¹, hprops₂.1, hprops₂.2.1, ?_⟩⟩
  · rw [hprops₁.2.2, hfc₂, omega2_def]
  · rw [hprops₂.2.2, fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne]

/-- **Theorem 1, Part 3** (`1 / 2 < α < 1`, `2 < n`, `n < 1 / (1 - α)`): for all nonnegative
nonconstant `x : Fin n → ℝ`,
`(n / (n - 1)) ^ (1 / α - 1) ≤ meanRatio α hn x ≤ omega3 n α`. -/
theorem theorem1_part3 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hnα : (n : ℝ) < 1 / (1 - α)) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hx_ne : ∃ i j, x i ≠ x j) :
    ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) ≤ meanRatio α (Nat.zero_lt_of_lt hn) x ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x ≤ omega3 n α := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hα0 : 0 < α := by linarith
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα0; have hr1 : 1 < 1 / α := (one_lt_div hα0).mpr hα2
  obtain ⟨y, hy_mem, _, hy_ne, hmr_eq⟩ := scale_to_unitSimplex hn₀ α hx hx_ne
  obtain ⟨t_min, ht_min, t_max, ht_max, hbounds⟩ :=
    qFun_bounds_on_unitSimplex_by_fCurve_pos hr0 hr1.ne' hn
  obtain ⟨_, _, _, hnu_gt1, _, _, hf_bounds⟩ := nu3_attained hn hα1 hα2 hnα
  have hq_low : nu3 n α ≤ qFun (1 / α) hn₀ y :=
    (hf_bounds t_min ht_min).1.trans (hbounds y hy_mem).1
  have hq_high : qFun (1 / α) hn₀ y ≤ fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ :=
    (hbounds y hy_mem).2.trans (hf_bounds t_max ht_max).2
  rw [← hmr_eq, meanRatio_eq_qFun_div hn₁ hα0.ne' hα2.ne hy_mem hy_ne (fun h ↦ absurd h hα0.not_gt),
    omega3_def, ← fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne']
  exact ⟨div_sub_one_antitone hq_high (.inr (hnu_gt1.trans_le hq_low)),
    div_sub_one_antitone hq_low (.inr hnu_gt1)⟩

/-- Sharpness of **Theorem 1, Part 3**: both `(n / (n - 1)) ^ (1 / α - 1)` and `omega3 n α`
(with strictly positive entries) are attained by nonconstant tuples. -/
theorem theorem1_part3_sharp {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hnα : (n : ℝ) < 1 / (1 - α)) :
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1)) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = omega3 n α) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hinv := inv_mem_Ioo hn₁
  have hα0 : 0 < α := by linarith
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα0; have hr1 : 1 < 1 / α := (one_lt_div hα0).mpr hα2
  obtain ⟨c₃, hc₃, hfc₃, _, _, _, _⟩ := nu3_attained hn hα1 hα2 hnα
  have hc₃_oo : c₃ ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ := ⟨hc₃.1, hc₃.2.trans hinv.2⟩
  have hprops₁ := twoPointTuple_witness_props hn₁ hα0.ne' hα2.ne
    (hinv.1.trans hinv.2).le le_rfl hinv.2.ne' (fun h ↦ absurd h hα0.not_gt)
  have hprops₂ := twoPointTuple_witness_props hn₁ hα0.ne' hα2.ne hc₃_oo.1.le hc₃_oo.2.le
    hc₃.2.ne (fun h ↦ absurd h hα0.not_gt)
  refine ⟨⟨twoPointTuple n ((n : ℝ) - 1)⁻¹, hprops₁.1, hprops₁.2.1, ?_⟩,
    ⟨twoPointTuple n c₃, twoPointTuple_pos hn₁ hc₃_oo.1 hc₃_oo.2, hprops₂.2.1, ?_⟩⟩
  · rw [hprops₁.2.2, fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne']
  · rw [hprops₂.2.2, hfc₃, omega3_def]

/-- **Theorem 1, Part 4** (`(1/2 ≤ α < 1 ∧ 1/(1-α) ≤ n) ∨ (0 < α ≤ 1/2 ∧ 1/α ≤ n)`, `2 < n`):
for all nonnegative nonconstant `x : Fin n → ℝ`,
`(n / (n - 1)) ^ (1 / α - 1) ≤ meanRatio α hn x ≤ n ^ (1 / α - 1)`. -/
theorem theorem1_part4 {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ)))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : ∃ i j, x i ≠ x j) :
    ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) ≤ meanRatio α (Nat.zero_lt_of_lt hn) x ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x ≤ (n : ℝ) ^ (1 / α - 1) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
  have hα1 : α < 1 := hα.elim (fun h ↦ h.2.1) (fun h ↦ by linarith)
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα0; have hr1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
  obtain ⟨y, hy_mem, _, hy_ne, hmr_eq⟩ := scale_to_unitSimplex hn₀ α hx hx_ne
  obtain ⟨t_min, ht_min, t_max, ht_max, hbounds⟩ :=
    qFun_bounds_on_unitSimplex_by_fCurve_pos hr0 hr1.ne' hn
  have hmono := fCurve_strictMono_mid hn hα
  have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := (inv_mem_Ioo hn₁).1.trans (inv_mem_Ioo hn₁).2 |>.le
  have hq_low : fCurve n (1 / α) 0 ≤ qFun (1 / α) hn₀ y :=
    (hmono.monotoneOn ⟨le_rfl, hinv_nn⟩ ht_min ht_min.1).trans (hbounds y hy_mem).1
  have hq_high : qFun (1 / α) hn₀ y ≤ fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ :=
    (hbounds y hy_mem).2.trans (hmono.monotoneOn ht_max ⟨hinv_nn, le_rfl⟩ ht_max.2)
  have hf0_gt1 : 1 < fCurve n (1 / α) 0 := by
    rw [← qFun_twoPointTuple_eq_fCurve hn₁ hr0.ne' 0]
    exact one_lt_qFun_of_one_lt hr1 hn₁ (twoPointTuple_mem_unitSimplex hn₁ le_rfl hinv_nn)
  rw [← hmr_eq, meanRatio_eq_qFun_div hn₁ hα0.ne' hα1.ne hy_mem hy_ne (fun h ↦ absurd h hα0.not_gt),
    ← fCurve_div_sub_one_zero hn₁ hr0 hr1.ne', ← fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne']
  exact ⟨div_sub_one_antitone hq_high (.inr (hf0_gt1.trans_le hq_low)),
    div_sub_one_antitone hq_low (.inr hf0_gt1)⟩

/-- Sharpness of **Theorem 1, Part 4**: both `(n / (n - 1)) ^ (1 / α - 1)` and
`n ^ (1 / α - 1)` are attained by nonnegative nonconstant tuples. -/
theorem theorem1_part4_sharp {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ))) :
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1)) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = (n : ℝ) ^ (1 / α - 1)) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hinv := inv_mem_Ioo hn₁
  have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := (hinv.1.trans hinv.2).le
  have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
  have hα1 : α < 1 := hα.elim (fun h ↦ h.2.1) (fun h ↦ by linarith)
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα0; have hr1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
  have hprops₁ := twoPointTuple_witness_props hn₁ hα0.ne' hα1.ne hinv_nn le_rfl hinv.2.ne'
    (fun h ↦ absurd h hα0.not_gt)
  have hprops₂ := twoPointTuple_witness_props hn₁ hα0.ne' hα1.ne le_rfl hinv_nn hinv.1.ne
    (fun h ↦ absurd h hα0.not_gt)
  refine ⟨⟨twoPointTuple n ((n : ℝ) - 1)⁻¹, hprops₁.1, hprops₁.2.1, ?_⟩,
    ⟨twoPointTuple n 0, hprops₂.1, hprops₂.2.1, ?_⟩⟩
  · rw [hprops₁.2.2, fCurve_div_sub_one_inv_sub_one hn₁ hr0 hr1.ne']
  · rw [hprops₂.2.2, fCurve_div_sub_one_zero hn₁ hr0 hr1.ne']

/-- **Theorem 1, Part 5** (`0 < α < 1 / 2`, `2 < n`, `n < 1 / α`): for all nonnegative
nonconstant `x : Fin n → ℝ`,
`omega4 n α ≤ meanRatio α hn x ≤ n ^ (1 / α - 1)`. -/
theorem theorem1_part5 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : ∃ i j, x i ≠ x j) :
    omega4 n α ≤ meanRatio α (Nat.zero_lt_of_lt hn) x ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x ≤ (n : ℝ) ^ (1 / α - 1) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα1
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := (inv_mem_Ioo hn₁).1.trans (inv_mem_Ioo hn₁).2 |>.le
  obtain ⟨y, hy_mem, _, hy_ne, hmr_eq⟩ := scale_to_unitSimplex hn₀ α hx hx_ne
  obtain ⟨t_min, ht_min, t_max, ht_max, hbounds⟩ :=
    qFun_bounds_on_unitSimplex_by_fCurve_pos hr0 hr1.ne' hn
  obtain ⟨_, _, _, _, _, hf_bounds⟩ := nu4_attained hn hα1 hα2 hnα
  have hq_low : fCurve n (1 / α) 0 ≤ qFun (1 / α) hn₀ y :=
    (hf_bounds t_min ht_min).1.trans (hbounds y hy_mem).1
  have hq_high : qFun (1 / α) hn₀ y ≤ nu4 n α :=
    (hbounds y hy_mem).2.trans (hf_bounds t_max ht_max).2
  have hf0_gt1 : 1 < fCurve n (1 / α) 0 := by
    rw [← qFun_twoPointTuple_eq_fCurve hn₁ hr0.ne' 0]
    exact one_lt_qFun_of_one_lt hr1 hn₁ (twoPointTuple_mem_unitSimplex hn₁ le_rfl hinv_nn)
  rw [← hmr_eq, meanRatio_eq_qFun_div hn₁ hα1.ne' (by linarith) hy_mem hy_ne
    (fun h ↦ absurd h hα1.not_gt), omega4_def, ← fCurve_div_sub_one_zero hn₁ hr0 hr1.ne']
  exact ⟨div_sub_one_antitone hq_high (.inr (hf0_gt1.trans_le hq_low)),
    div_sub_one_antitone hq_low (.inr hf0_gt1)⟩

/-- Sharpness of **Theorem 1, Part 5**: both `omega4 n α` (with strictly positive entries) and
`n ^ (1 / α - 1)` are attained by nonconstant tuples (`0 < α < 1 / 2`, `2 < n`, `n < 1 / α`). -/
theorem theorem1_part5_sharp {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) :
    (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = omega4 n α) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (Nat.zero_lt_of_lt hn) x = (n : ℝ) ^ (1 / α - 1)) := by
  have hn₁ : 1 < n := lt_trans one_lt_two hn; have hinv := inv_mem_Ioo hn₁
  have hr0 : 0 < 1 / α := one_div_pos.mpr hα1
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  obtain ⟨c₄, hc₄, hfc₄, _, _, _⟩ := nu4_attained hn hα1 hα2 hnα
  have hc₄_oo : c₄ ∈ Set.Ioo (0 : ℝ) ((n : ℝ) - 1)⁻¹ := ⟨hinv.1.trans hc₄.1, hc₄.2⟩
  have hprops₁ := twoPointTuple_witness_props hn₁ hα1.ne' (by linarith) hc₄_oo.1.le hc₄_oo.2.le
    hc₄.1.ne' (fun h ↦ absurd h hα1.not_gt)
  have hprops₂ := twoPointTuple_witness_props hn₁ hα1.ne' (by linarith) le_rfl
    (hinv.1.trans hinv.2).le hinv.1.ne (fun h ↦ absurd h hα1.not_gt)
  refine ⟨⟨twoPointTuple n c₄, twoPointTuple_pos hn₁ hc₄_oo.1 hc₄_oo.2, hprops₁.2.1, ?_⟩,
    ⟨twoPointTuple n 0, hprops₂.1, hprops₂.2.1, ?_⟩⟩
  · rw [hprops₁.2.2, hfc₄, omega4_def]
  · rw [hprops₂.2.2, fCurve_div_sub_one_zero hn₁ hr0 hr1.ne']

/-! ### 2. AM–GM interpolation corollaries, line 504 check, and `P_r^r` substitution -/

/-- **AM–GM interpolation corollary (Part 4)** (`2 < n`): for all nonnegative `x : Fin n → ℝ`,
`δ P_α + (1 - δ) G_n ≤ A_n ≤ η P_α + (1 - η) G_n`, where `δ = (n / (n - 1)) ^ (1 / α - 1)`
and `η = n ^ (1 / α - 1)`. -/
theorem am_gm_interpolation_part4 {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ)))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let hn₀ := Nat.zero_lt_of_lt hn
    let δ : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1)
    let η : ℝ := (n : ℝ) ^ (1 / α - 1)
    δ * Real.powerMean (α : EReal) hn₀ x + (1 - δ) * geomMean hn₀ x ≤ arithMean hn₀ x ∧
      arithMean hn₀ x ≤ η * Real.powerMean (α : EReal) hn₀ x + (1 - η) * geomMean hn₀ x := by
  intro hn₀ δ η
  have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
  by_cases hx_ne : ∃ i j, x i ≠ x j
  · obtain ⟨hlow, hhigh⟩ := theorem1_part4 hn hα hx hx_ne
    have hPG : 0 < Real.powerMean (α : EReal) hn₀ x - geomMean hn₀ x := sub_pos.mpr (by
      rw [geomMean_apply]
      exact powerMean_lt_of_nonneg_of_pos_right hα0 hα0 hn₀ hx hx_ne)
    rw [meanRatio_apply, le_div_iff₀ hPG] at hlow
    rw [meanRatio_apply, div_le_iff₀ hPG] at hhigh
    exact ⟨by linarith, by linarith⟩
  · push Not at hx_ne
    have hc : x = fun _ ↦ x ⟨0, hn₀⟩ := funext fun i ↦ hx_ne i ⟨0, hn₀⟩
    have hc0 : 0 ≤ x ⟨0, hn₀⟩ := hx ⟨0, hn₀⟩
    rw [hc, arithMean_apply, geomMean_apply, Real.powerMean_const _ hn₀ hc0,
      Real.powerMean_const _ hn₀ hc0, Real.powerMean_const _ hn₀ hc0]
    exact ⟨by linarith, by linarith⟩

/-- Optimality of the constants `δ` and `η` in `am_gm_interpolation_part4`. -/
theorem am_gm_interpolation_part4_best {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ))) :
    let hn₀ := Nat.zero_lt_of_lt hn
    let δ : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1)
    let η : ℝ := (n : ℝ) ^ (1 / α - 1)
    (∀ δ' : ℝ, (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        δ' * Real.powerMean (α : EReal) hn₀ x + (1 - δ') * geomMean hn₀ x ≤ arithMean hn₀ x) →
      δ' ≤ δ) ∧
    (∀ η' : ℝ, (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        arithMean hn₀ x ≤ η' * Real.powerMean (α : EReal) hn₀ x + (1 - η') * geomMean hn₀ x) →
      η ≤ η') := by
  intro hn₀ δ η
  have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
  obtain ⟨⟨x₁, hx₁, hx₁_ne, hmr₁⟩, ⟨x₂, hx₂, hx₂_ne, hmr₂⟩⟩ := theorem1_part4_sharp hn hα
  refine ⟨fun δ' hδ' ↦ ?_, fun η' hη' ↦ ?_⟩
  · have hPG : 0 < Real.powerMean (α : EReal) hn₀ x₁ - geomMean hn₀ x₁ := sub_pos.mpr (by
      rw [geomMean_apply]
      exact powerMean_lt_of_nonneg_of_pos_right hα0 hα0 hn₀ hx₁ hx₁_ne)
    have h1 := hδ' x₁ hx₁
    dsimp only [δ]
    rw [← hmr₁, meanRatio_apply, le_div_iff₀ hPG]
    linarith
  · have hPG : 0 < Real.powerMean (α : EReal) hn₀ x₂ - geomMean hn₀ x₂ := sub_pos.mpr (by
      rw [geomMean_apply]
      exact powerMean_lt_of_nonneg_of_pos_right hα0 hα0 hn₀ hx₂ hx₂_ne)
    have h2 := hη' x₂ hx₂
    dsimp only [η]
    rw [← hmr₂, meanRatio_apply, div_le_iff₀ hPG]
    linarith

/-- Concrete counterexample to the literal hypothesis on line 504 (`α ≤ 1/2`, missing `0 < α`):
at `n = 3`, `α = -1`, `η = 3 ^ (1 / (-1) - 1) = 1 / 9`, and `x = ![1, 1, 2]`,
`A_3(x) > η P_{-1}(x) + (1 - η) G_3(x)`. -/
theorem line504_literal_counterexample :
    let n : ℕ := 3
    let hn : 0 < n := by decide
    let α : ℝ := -1
    let η : ℝ := (n : ℝ) ^ (1 / α - 1)
    let x : Fin n → ℝ := ![1, 1, 2]
    α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ) ∧ (∀ i, 0 < x i) ∧
      ¬(arithMean hn x ≤ η * Real.powerMean (α : EReal) hn x + (1 - η) * geomMean hn x) := by
  intro n hn α η x
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  refine ⟨by norm_num [α], by norm_num [α, n], hx_pos, ?_⟩
  have hA : arithMean hn x = 4 / 3 := by
    rw [arithMean_eq_sum_div, Fin.sum_univ_three]; norm_num [x, n]
  have hP : Real.powerMean (α : EReal) hn x = 6 / 5 := by
    change Real.powerMean (-1 : EReal) hn x = 6 / 5
    rw [Real.powerMean_neg_one hn hx_pos, Fin.sum_univ_three]; norm_num [x, n]
  have hG_eq : geomMean hn x = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [geomMean_eq_prod_rpow, Fin.prod_univ_three]; norm_num [x, n]
  have hG_lt : geomMean hn x < 13 / 10 := by
    rw [hG_eq]
    have hpow : (2 : ℝ) < (13 / 10 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlt := Real.rpow_lt_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (13 / 10 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hlt
    simpa [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] using hlt
  have hη : η = 1 / 9 := by
    dsimp only [η, n, α]
    rw [show (1 / (-1 : ℝ) - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  rw [hA, hP, hη]; linarith

private lemma finset_prod_rpow_eq {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (r : ℝ) :
    ∏ i : Fin n, x i ^ r = (∏ i : Fin n, x i) ^ r := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (hx a) (Finset.prod_nonneg fun i _ ↦ hx i)]

private lemma rpow_mean_identities {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) {x : Fin n → ℝ}
    (hx : (∀ i, 0 < x i) ∨ (0 < α ∧ ∀ i, 0 ≤ x i)) :
    let r : ℝ := 1 / α
    let y : Fin n → ℝ := fun i ↦ x i ^ r
    geomMean hn y = geomMean hn x ^ r ∧
      arithMean hn y = Real.powerMean (r : EReal) hn x ^ r ∧
      Real.powerMean (α : EReal) hn y = arithMean hn x ^ r := by
  intro r y
  have hr : r ≠ 0 := one_div_ne_zero hα
  have hx_nn : ∀ i, 0 ≤ x i := hx.elim (fun h i ↦ (h i).le) (fun h ↦ h.2)
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ Real.rpow_nonneg (hx_nn i) r
  refine ⟨?_, ?_, ?_⟩
  · rw [geomMean_eq_prod_rpow, geomMean_eq_prod_rpow]
    have hprod_nn : 0 ≤ ∏ i : Fin n, x i := Finset.prod_nonneg fun i _ ↦ hx_nn i
    rw [show (∏ i : Fin n, y i) = (∏ i : Fin n, x i) ^ r from finset_prod_rpow_eq hx_nn r,
      ← Real.rpow_mul hprod_nn, ← Real.rpow_mul hprod_nn, mul_comm r]
  · rw [arithMean_eq_sum_div]
    have hsum_nn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, x i ^ r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hy_nn i)
    have hP : Real.powerMean (r : EReal) hn x =
        ((1 / (n : ℝ)) * ∑ i : Fin n, x i ^ r) ^ (1 / r) := hx.elim
      (fun h ↦ Real.powerMean_coe_of_pos hr hn h)
      (fun ⟨hα0, _⟩ ↦ Real.powerMean_coe_of_pos_order (one_div_pos.mpr hα0) hn x)
    rw [hP, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hr, Real.rpow_one, one_div, inv_mul_eq_div]
  · have hy_pow : ∀ i, y i ^ α = x i := fun i ↦ by
      rcases hx with hx_pos | ⟨hα0, _⟩
      · dsimp only [y]; rw [← Real.rpow_mul (hx_pos i).le, one_div_mul_cancel hα, Real.rpow_one]
      · rcases eq_or_lt_of_le (hx_nn i) with hi0 | hi_pos
        · dsimp only [y, r]
          rw [← hi0, Real.zero_rpow (one_div_ne_zero hα0.ne'), Real.zero_rpow hα0.ne']
        · dsimp only [y]; rw [← Real.rpow_mul hi_pos.le, one_div_mul_cancel hα, Real.rpow_one]
    have hP : Real.powerMean (α : EReal) hn y =
        ((1 / (n : ℝ)) * ∑ i : Fin n, y i ^ α) ^ (1 / α) := hx.elim
      (fun h ↦ Real.powerMean_coe_of_pos hα hn fun i ↦ Real.rpow_pos_of_pos (h i) r)
      (fun ⟨hα0, _⟩ ↦ Real.powerMean_coe_of_pos_order hα0 hn y)
    rw [hP, Finset.sum_congr rfl fun i _ ↦ hy_pow i, arithMean_eq_sum_div, one_div, inv_mul_eq_div]

/-- Substitution identity (`r = 1 / α`): setting `y i := x i ^ r`,
`(P_r(x)^r - G_n(x)^r) / (A_n(x)^r - G_n(x)^r) = meanRatio α hn y`. -/
theorem rpow_ratio_eq_meanRatio {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) {x : Fin n → ℝ}
    (hx : (∀ i, 0 < x i) ∨ (0 < α ∧ ∀ i, 0 ≤ x i)) :
    let r : ℝ := 1 / α
    let y : Fin n → ℝ := fun i ↦ x i ^ r
    (Real.powerMean (r : EReal) hn x ^ r - geomMean hn x ^ r) /
        (arithMean hn x ^ r - geomMean hn x ^ r) = meanRatio α hn y := by
  intro r y
  obtain ⟨hG, hA, hP_y⟩ := rpow_mean_identities hn hα hx
  rw [meanRatio_apply, hA, hG, hP_y]

private lemma exists_rpow_ne_of_ne {n : ℕ} {x : Fin n → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hx_ne : ∃ i j, x i ≠ x j) {r : ℝ} (hr : r ≠ 0) :
    ∃ i j, x i ^ r ≠ x j ^ r := by
  rcases hx_ne with ⟨i, j, hij⟩
  exact ⟨i, j, fun h ↦ hij ((Real.rpow_left_inj (hx_nn i) (hx_nn j) hr).mp h)⟩

/-- Substitution corollary transferring all five parts of Theorem 1 to
`(P_r^r - G_n^r) / (A_n^r - G_n^r)` with `r = 1 / α` (`2 < n`). -/
theorem theorem1_rpow_ratio {n : ℕ} (hn : 2 < n) {α : ℝ} :
    let hn₀ := Nat.zero_lt_of_lt hn
    let r : ℝ := 1 / α
    (α < 0 → ∀ {x : Fin n → ℝ}, (∀ i, 0 < x i) → (∃ i j, x i ≠ x j) →
      (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
        (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ≤ omega1 n α) ∧
    (1 < α → ∀ {x : Fin n → ℝ}, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
      omega2 n α ≤ (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
          (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ∧
        (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
          (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1)) ∧
    (1 / 2 < α → α < 1 → (n : ℝ) < 1 / (1 - α) →
      ∀ {x : Fin n → ℝ}, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1) ≤
            (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
              (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ∧
          (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
            (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ≤ omega3 n α) ∧
    (((1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
        (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ))) →
      ∀ {x : Fin n → ℝ}, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1) ≤
            (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
              (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ∧
          (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
            (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ≤ (n : ℝ) ^ (r - 1)) ∧
    (0 < α → α < 1 / 2 → (n : ℝ) < 1 / α →
      ∀ {x : Fin n → ℝ}, (∀ i, 0 ≤ x i) → (∃ i j, x i ≠ x j) →
        omega4 n α ≤ (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
            (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ∧
          (Real.powerMean (r : EReal) hn₀ x ^ r - geomMean hn₀ x ^ r) /
            (arithMean hn₀ x ^ r - geomMean hn₀ x ^ r) ≤ (n : ℝ) ^ (r - 1)) := by
  intro hn₀ r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hα x hx hx_ne
    rw [rpow_ratio_eq_meanRatio hn₀ hα.ne (.inl hx)]
    exact theorem1_part1 hn hα (fun i ↦ Real.rpow_pos_of_pos (hx i) r)
      (exists_rpow_ne_of_ne (fun i ↦ (hx i).le) hx_ne (one_div_ne_zero hα.ne))
  · intro hα x hx hx_ne
    have hα0 : 0 < α := zero_lt_one.trans hα
    rw [rpow_ratio_eq_meanRatio hn₀ hα0.ne' (.inr ⟨hα0, hx⟩)]
    exact theorem1_part2 hn hα (fun i ↦ Real.rpow_nonneg (hx i) r)
      (exists_rpow_ne_of_ne hx hx_ne (one_div_ne_zero hα0.ne'))
  · intro hα1 hα2 hnα x hx hx_ne
    have hα0 : 0 < α := by linarith
    rw [rpow_ratio_eq_meanRatio hn₀ hα0.ne' (.inr ⟨hα0, hx⟩)]
    exact theorem1_part3 hn hα1 hα2 hnα (fun i ↦ Real.rpow_nonneg (hx i) r)
      (exists_rpow_ne_of_ne hx hx_ne (one_div_ne_zero hα0.ne'))
  · intro hα x hx hx_ne
    have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
    rw [rpow_ratio_eq_meanRatio hn₀ hα0.ne' (.inr ⟨hα0, hx⟩)]
    exact theorem1_part4 hn hα (fun i ↦ Real.rpow_nonneg (hx i) r)
      (exists_rpow_ne_of_ne hx hx_ne (one_div_ne_zero hα0.ne'))
  · intro hα1 hα2 hnα x hx hx_ne
    rw [rpow_ratio_eq_meanRatio hn₀ hα1.ne' (.inr ⟨hα1, hx⟩)]
    exact theorem1_part5 hn hα1 hα2 hnα (fun i ↦ Real.rpow_nonneg (hx i) r)
      (exists_rpow_ne_of_ne hx hx_ne (one_div_ne_zero hα1.ne'))

/-- **`P_r^r` interpolation corollary (Part 4)** (`r = 1 / α`, `2 < n`): for all nonnegative
`x : Fin n → ℝ`, `δ A_n^r + (1 - δ) G_n^r ≤ P_r^r ≤ η A_n^r + (1 - η) G_n^r`. -/
theorem am_gm_rpow_interpolation_part4 {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ)))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let hn₀ := Nat.zero_lt_of_lt hn
    let r : ℝ := 1 / α
    let δ : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1)
    let η : ℝ := (n : ℝ) ^ (r - 1)
    δ * arithMean hn₀ x ^ r + (1 - δ) * geomMean hn₀ x ^ r ≤
        Real.powerMean (r : EReal) hn₀ x ^ r ∧
      Real.powerMean (r : EReal) hn₀ x ^ r ≤
        η * arithMean hn₀ x ^ r + (1 - η) * geomMean hn₀ x ^ r := by
  intro hn₀ r δ η
  have hα0 : 0 < α := hα.elim (fun h ↦ by linarith) (fun h ↦ h.1)
  let y : Fin n → ℝ := fun i ↦ x i ^ r
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ Real.rpow_nonneg (hx i) r
  have h_eq := am_gm_interpolation_part4 hn hα hy_nn
  obtain ⟨hG, hA, hP⟩ := rpow_mean_identities hn₀ hα0.ne' (.inr ⟨hα0, hx⟩)
  dsimp only at h_eq ⊢
  rw [hG, hA, hP] at h_eq
  exact h_eq

/-! ### 3. Theorem 2: Monotonicity and convergence of `ω₁..ω₄` -/

private lemma snoc_sum_map {n : ℕ} (f : Fin n → ℝ) (c : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin (n + 1), g (Fin.snoc (α := fun _ ↦ ℝ) f c i) = (∑ i : Fin n, g (f i)) + g c := by
  rw [Fin.sum_univ_castSucc]; simp

private lemma snoc_prod {n : ℕ} (f : Fin n → ℝ) (c : ℝ) :
    ∏ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) f c i = (∏ i : Fin n, f i) * c := by
  rw [Fin.prod_univ_castSucc]; simp

private lemma snoc_pos {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) {c : ℝ} (hc : 0 < c) :
    ∀ i : Fin (n + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) f c i := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hc
  | cast j => simpa using hf j

private lemma snoc_ne {n : ℕ} {f : Fin n → ℝ} (hf : ∃ i j, f i ≠ f j) (c : ℝ) :
    ∃ i j : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) f c i ≠ Fin.snoc (α := fun _ ↦ ℝ) f c j := by
  rcases hf with ⟨i, j, hij⟩
  exact ⟨i.castSucc, j.castSucc, by simpa using hij⟩

private lemma arithMean_snoc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    arithMean (Nat.succ_pos n) (Fin.snoc x c) = ((n : ℝ) * arithMean hn x + c) / ((n : ℝ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [arithMean_eq_sum_div, arithMean_eq_sum_div,
    show ∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℝ) x c i =
      ∑ i : Fin (n + 1), id (Fin.snoc (α := fun _ ↦ ℝ) x c i) from rfl, snoc_sum_map x c id]
  dsimp only [id_eq]; push_cast; field_simp [hn0]

private lemma geomMean_snoc_geomMean {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    geomMean (Nat.succ_pos n) (Fin.snoc x (geomMean hn x)) = geomMean hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx i
  rw [geomMean_eq_prod_rpow, geomMean_eq_prod_rpow, snoc_prod]
  nth_rw 1 [← Real.rpow_one (∏ i : Fin n, x i)]
  rw [← Real.rpow_add hP_pos, ← Real.rpow_mul hP_pos.le]
  congr 1; push_cast; field_simp [hn_pos.ne']

private lemma powerMean_snoc_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {c : ℝ} (hc : 0 < c) :
    Real.powerMean (α : EReal) (Nat.succ_pos n) (Fin.snoc x c) =
      Real.powerMean (α : EReal) (Nat.succ_pos n)
        (Fin.snoc (fun _ : Fin n ↦ Real.powerMean (α : EReal) hn x) c) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP_pos : 0 < Real.powerMean (α : EReal) hn x := Real.powerMean_pos _ hn hx
  have hsum_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, x i ^ α := mul_pos (one_div_pos.mpr hn_pos)
    (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) α) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have hpow : (n : ℝ) * Real.powerMean (α : EReal) hn x ^ α = ∑ i : Fin n, x i ^ α := by
    rw [Real.powerMean_coe_of_pos hα hn hx, ← Real.rpow_mul hsum_pos.le,
      one_div_mul_cancel hα, Real.rpow_one]
    field_simp [hn_pos.ne']
  rw [Real.powerMean_coe_of_pos hα (Nat.succ_pos n) (snoc_pos hx hc),
    Real.powerMean_coe_of_pos hα (Nat.succ_pos n) (snoc_pos (fun _ ↦ hP_pos) hc),
    snoc_sum_map x c (· ^ α), snoc_sum_map _ c (· ^ α), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hpow]

private lemma powerMean_snoc_geomMean_cmp {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : α ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    let x' : Fin (n + 1) → ℝ := Fin.snoc x (geomMean hn x)
    (α < 1 → Real.powerMean (α : EReal) (Nat.succ_pos n) x' <
      ((n : ℝ) * Real.powerMean (α : EReal) hn x + geomMean hn x) / ((n : ℝ) + 1)) ∧
    (1 < α → ((n : ℝ) * Real.powerMean (α : EReal) hn x + geomMean hn x) / ((n : ℝ) + 1) <
      Real.powerMean (α : EReal) (Nat.succ_pos n) x') := by
  intro x'
  have hG_pos : 0 < geomMean hn x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn hx
  have hP_pos : 0 < Real.powerMean (α : EReal) hn x := Real.powerMean_pos _ hn hx
  let w : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ Real.powerMean (α : EReal) hn x)
    (geomMean hn x)
  have hGP_ne : Real.powerMean (α : EReal) hn x ≠ geomMean hn x := by
    rw [geomMean_apply]
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · exact (Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hneg) hn hx hx_ne).ne
    · exact (Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hpos) hn hx hx_ne).ne'
  have hw_ne : ∃ i j : Fin (n + 1), w i ≠ w j :=
    ⟨Fin.castSucc ⟨0, hn⟩, Fin.last n, by
      dsimp only [w]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hGP_ne⟩
  have hmean1 : Real.powerMean 1 (Nat.succ_pos n) w =
      ((n : ℝ) * Real.powerMean (α : EReal) hn x + geomMean hn x) / ((n : ℝ) + 1) := by
    rw [Real.powerMean_one, show ∑ i : Fin (n + 1), w i = ∑ i : Fin (n + 1), id (w i) from rfl,
      snoc_sum_map _ _ id, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; simp [one_div, inv_mul_eq_div]
  refine ⟨fun hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · rw [powerMean_snoc_eq hn hα0 hx hG_pos, ← hmean1]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hα1) (Nat.succ_pos n)
      (snoc_pos (fun _ ↦ hP_pos) hG_pos) hw_ne
  · rw [powerMean_snoc_eq hn hα0 hx hG_pos, ← hmean1]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hα1) (Nat.succ_pos n)
      (snoc_pos (fun _ ↦ hP_pos) hG_pos) hw_ne

private lemma meanRatio_snoc_geomMean_lt {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : α ≠ 0) (hα1 : α < 1)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    meanRatio α hn x < meanRatio α (Nat.succ_pos n) (Fin.snoc x (geomMean hn x)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hG_pos : 0 < geomMean hn x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn hx
  have hGA : 0 < arithMean hn x - geomMean hn x := sub_pos.mpr (by
    rw [geomMean_apply, arithMean_apply]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr zero_lt_one) hn hx hx_ne)
  let x' : Fin (n + 1) → ℝ := Fin.snoc x (geomMean hn x)
  have hP_lt := (powerMean_snoc_geomMean_cmp hn hα0 hx hx_ne).1 hα1
  have hnum : arithMean (Nat.succ_pos n) x' - geomMean (Nat.succ_pos n) x' =
      ((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x) := by
    rw [arithMean_snoc hn x (geomMean hn x), geomMean_snoc_geomMean hn hx]
    field_simp [hn1_pos.ne']; ring
  have hden_lt : Real.powerMean (α : EReal) (Nat.succ_pos n) x' - geomMean (Nat.succ_pos n) x' <
      ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x) := by
    rw [geomMean_snoc_geomMean hn hx]
    linarith [show ((n : ℝ) * Real.powerMean (α : EReal) hn x + geomMean hn x) / ((n : ℝ) + 1) -
      geomMean hn x = ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x -
      geomMean hn x) by field_simp [hn1_pos.ne']; ring]
  have hC : 0 < ((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x) :=
    mul_pos (div_pos hn_pos hn1_pos) hGA
  rw [meanRatio_apply, meanRatio_apply, hnum,
    show (arithMean hn x - geomMean hn x) / (Real.powerMean (α : EReal) hn x - geomMean hn x) =
      (((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x)) /
        (((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x)) by
      rw [mul_div_mul_left _ _ (div_pos hn_pos hn1_pos).ne']]
  rcases lt_or_gt_of_ne hα0 with hneg | hpos
  · have hB_neg : ((n : ℝ) / ((n : ℝ) + 1)) *
        (Real.powerMean (α : EReal) hn x - geomMean hn x) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hn_pos hn1_pos) (sub_neg.mpr (by
        rw [geomMean_apply]
        exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hneg) hn hx hx_ne))
    rw [← neg_lt_neg_iff, ← div_neg, ← div_neg]
    exact div_lt_div_of_pos_left hC (neg_pos.mpr hB_neg) (neg_lt_neg hden_lt)
  · have hA_pos : 0 < Real.powerMean (α : EReal) (Nat.succ_pos n) x' -
        geomMean (Nat.succ_pos n) x' := sub_pos.mpr (by
      rw [geomMean_apply]
      exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hpos) (Nat.succ_pos n)
        (snoc_pos hx hG_pos) (snoc_ne hx_ne _))
    exact div_lt_div_of_pos_left hC hA_pos hden_lt

private lemma meanRatio_snoc_geomMean_gt {n : ℕ} (hn : 0 < n) {α : ℝ} (hα1 : 1 < α)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    meanRatio α (Nat.succ_pos n) (Fin.snoc x (geomMean hn x)) < meanRatio α hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hGA : 0 < arithMean hn x - geomMean hn x := sub_pos.mpr (by
    rw [geomMean_apply, arithMean_apply]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr zero_lt_one) hn hx hx_ne)
  let x' : Fin (n + 1) → ℝ := Fin.snoc x (geomMean hn x)
  have hP_gt := (powerMean_snoc_geomMean_cmp hn (zero_lt_one.trans hα1).ne' hx hx_ne).2 hα1
  have hnum : arithMean (Nat.succ_pos n) x' - geomMean (Nat.succ_pos n) x' =
      ((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x) := by
    rw [arithMean_snoc hn x (geomMean hn x), geomMean_snoc_geomMean hn hx]
    field_simp [hn1_pos.ne']; ring
  have hden_gt : ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x) <
      Real.powerMean (α : EReal) (Nat.succ_pos n) x' - geomMean (Nat.succ_pos n) x' := by
    rw [geomMean_snoc_geomMean hn hx]
    linarith [show ((n : ℝ) * Real.powerMean (α : EReal) hn x + geomMean hn x) / ((n : ℝ) + 1) -
      geomMean hn x = ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x -
      geomMean hn x) by field_simp [hn1_pos.ne']; ring]
  have hB_pos : 0 < ((n : ℝ) / ((n : ℝ) + 1)) *
      (Real.powerMean (α : EReal) hn x - geomMean hn x) :=
    mul_pos (div_pos hn_pos hn1_pos) (sub_pos.mpr (by
      rw [geomMean_apply]
      exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr (zero_lt_one.trans hα1))
        hn hx hx_ne))
  have hC : 0 < ((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x) :=
    mul_pos (div_pos hn_pos hn1_pos) hGA
  rw [meanRatio_apply, meanRatio_apply, hnum,
    show (arithMean hn x - geomMean hn x) / (Real.powerMean (α : EReal) hn x - geomMean hn x) =
      (((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - geomMean hn x)) /
        (((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x)) by
      rw [mul_div_mul_left _ _ (div_pos hn_pos hn1_pos).ne']]
  exact div_lt_div_of_pos_left hC hB_pos hden_gt

private lemma powerMean_snoc_powerMean {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    Real.powerMean (α : EReal) (Nat.succ_pos n) (Fin.snoc x (Real.powerMean (α : EReal) hn x)) =
      Real.powerMean (α : EReal) hn x := by
  have hP_pos : 0 < Real.powerMean (α : EReal) hn x := Real.powerMean_pos _ hn hx
  rw [powerMean_snoc_eq hn hα hx hP_pos]
  have hconst : Fin.snoc (fun _ : Fin n ↦ Real.powerMean (α : EReal) hn x)
      (Real.powerMean (α : EReal) hn x) =
      fun _ : Fin (n + 1) ↦ Real.powerMean (α : EReal) hn x := by
    ext i; induction i using Fin.lastCases <;> simp
  rw [hconst, Real.powerMean_const _ (Nat.succ_pos n) hP_pos.le]

private lemma meanRatio_snoc_powerMean_lt {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hx_ne : ∃ i j, x i ≠ x j) :
    meanRatio α (Nat.succ_pos n) (Fin.snoc x (Real.powerMean (α : EReal) hn x)) <
      meanRatio α hn x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hG_pos : 0 < geomMean hn x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn hx
  have hP_pos : 0 < Real.powerMean (α : EReal) hn x := Real.powerMean_pos _ hn hx
  have hGP_lt : geomMean hn x < Real.powerMean (α : EReal) hn x := by
    rw [geomMean_apply]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hα0) hn hx hx_ne
  have hPA_lt : 0 < arithMean hn x - Real.powerMean (α : EReal) hn x := sub_pos.mpr (by
    rw [arithMean_apply]
    exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr hα1) hn hx hx_ne)
  let x'' : Fin (n + 1) → ℝ := Fin.snoc x (Real.powerMean (α : EReal) hn x)
  let u : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ geomMean hn x)
    (Real.powerMean (α : EReal) hn x)
  have hu_ne : ∃ i j : Fin (n + 1), u i ≠ u j :=
    ⟨Fin.castSucc ⟨0, hn⟩, Fin.last n, by
      dsimp only [u]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hGP_lt.ne⟩
  have hprod_eq : ∏ i : Fin (n + 1), x'' i = ∏ i : Fin (n + 1), u i := by
    rw [snoc_prod, snoc_prod, Finset.prod_const, Finset.card_fin]
    have hGn : geomMean hn x ^ n = ∏ i : Fin n, x i := by
      rw [geomMean_eq_prod_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.prod_pos fun i _ ↦ hx i).le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rw [hGn]
  have hG_lt : geomMean (Nat.succ_pos n) x'' <
      ((n : ℝ) * geomMean hn x + Real.powerMean (α : EReal) hn x) / ((n : ℝ) + 1) := by
    have hlt := Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr zero_lt_one) (Nat.succ_pos n)
      (snoc_pos (fun _ ↦ hG_pos) hP_pos) hu_ne
    rw [EReal.coe_zero, EReal.coe_one, Real.powerMean_zero, ← hprod_eq,
      ← geomMean_eq_prod_rpow (Nat.succ_pos n), Real.powerMean_one,
      show ∑ i : Fin (n + 1), u i = ∑ i : Fin (n + 1), id (u i) from rfl,
      snoc_sum_map _ _ id, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlt
    push_cast at hlt; simpa [one_div, inv_mul_eq_div] using hlt
  have hP_eq : Real.powerMean (α : EReal) (Nat.succ_pos n) x'' = Real.powerMean (α : EReal) hn x :=
    powerMean_snoc_powerMean hn hα0.ne' hx
  have hAP_eq : arithMean (Nat.succ_pos n) x'' - Real.powerMean (α : EReal) (Nat.succ_pos n) x'' =
      ((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - Real.powerMean (α : EReal) hn x) := by
    rw [arithMean_snoc hn x (Real.powerMean (α : EReal) hn x), hP_eq]
    field_simp [hn1_pos.ne']; ring
  have hPG_gt : ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x) <
      Real.powerMean (α : EReal) (Nat.succ_pos n) x'' - geomMean (Nat.succ_pos n) x'' := by
    rw [hP_eq]
    linarith [show Real.powerMean (α : EReal) hn x -
      ((n : ℝ) * geomMean hn x + Real.powerMean (α : EReal) hn x) / ((n : ℝ) + 1) =
      ((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x) by
      field_simp [hn1_pos.ne']; ring]
  have hPG_x : 0 < Real.powerMean (α : EReal) hn x - geomMean hn x := sub_pos.mpr hGP_lt
  have hPG_x'' : 0 < Real.powerMean (α : EReal) (Nat.succ_pos n) x'' -
      geomMean (Nat.succ_pos n) x'' :=
    (mul_pos (div_pos hn_pos hn1_pos) hPG_x).trans hPG_gt
  have hsplit1 : meanRatio α (Nat.succ_pos n) x'' = 1 +
      (arithMean (Nat.succ_pos n) x'' - Real.powerMean (α : EReal) (Nat.succ_pos n) x'') /
        (Real.powerMean (α : EReal) (Nat.succ_pos n) x'' - geomMean (Nat.succ_pos n) x'') := by
    rw [meanRatio_apply]; field_simp [hPG_x''.ne']; ring
  have hsplit2 : meanRatio α hn x = 1 +
      (((n : ℝ) / ((n : ℝ) + 1)) * (arithMean hn x - Real.powerMean (α : EReal) hn x)) /
        (((n : ℝ) / ((n : ℝ) + 1)) * (Real.powerMean (α : EReal) hn x - geomMean hn x)) := by
    rw [meanRatio_apply, mul_div_mul_left _ _ (div_pos hn_pos hn1_pos).ne']
    field_simp [hPG_x.ne']; ring
  rw [hsplit1, hsplit2, hAP_eq]
  have hquot := div_lt_div_of_pos_left (mul_pos (div_pos hn_pos hn1_pos) hPA_lt)
    (mul_pos (div_pos hn_pos hn1_pos) hPG_x) hPG_gt
  linarith

private lemma strictMonoOn_of_nat_step {P : ℕ → Prop}
    (hconv : ∀ a b c : ℕ, P a → P c → a ≤ b → b ≤ c → P b)
    {f : ℕ → ℝ} (hstep : ∀ n : ℕ, P n → P (n + 1) → f n < f (n + 1)) :
    StrictMonoOn f {n : ℕ | P n} := by
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero => exact hstep a ha hb
  | succ k ih =>
    have hm : P (a + k + 1) := hconv a (a + k + 1) (a + (k + 1) + 1) ha hb (by omega) (by omega)
    exact (ih hm (by omega)).trans (hstep (a + k + 1) hm hb)

private lemma strictAntiOn_of_nat_step {P : ℕ → Prop}
    (hconv : ∀ a b c : ℕ, P a → P c → a ≤ b → b ≤ c → P b)
    {f : ℕ → ℝ} (hstep : ∀ n : ℕ, P n → P (n + 1) → f (n + 1) < f n) :
    StrictAntiOn f {n : ℕ | P n} := by
  intro a ha b hb hab
  have := strictMonoOn_of_nat_step hconv (f := fun n ↦ -f n)
    (fun n hn₁ hn₂ ↦ neg_lt_neg (hstep n hn₁ hn₂)) ha hb hab
  exact neg_lt_neg_iff.mp this

/-- **Theorem 2, Part 1 (monotonicity)** (`α < 0`): `omega1 n α` is strictly increasing for
`2 < n`. -/
theorem theorem2_part1_strictMono {α : ℝ} (hα : α < 0) :
    StrictMonoOn (fun n : ℕ ↦ omega1 n α) {n : ℕ | 2 < n} := by
  refine strictMonoOn_of_nat_step (fun a b c ha _ hab _ ↦ ha.trans_le hab) fun n hn _ ↦ ?_
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨x, hx, hx_ne, hmr⟩ := theorem1_part1_sharp hn hα
  have hG_pos : 0 < geomMean hn₀ x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn₀ hx
  have hlt := meanRatio_snoc_geomMean_lt hn₀ hα.ne (hα.trans zero_lt_one) hx hx_ne
  have hle := theorem1_part1 (by omega : 2 < n + 1) hα (snoc_pos hx hG_pos) (snoc_ne hx_ne _)
  exact hmr ▸ hlt.trans_le hle

/-- **Theorem 2, Part 2 (monotonicity)** (`1 < α`): `omega2 n α` is strictly decreasing for
`2 < n`. -/
theorem theorem2_part2_strictAnti {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (fun n : ℕ ↦ omega2 n α) {n : ℕ | 2 < n} := by
  refine strictAntiOn_of_nat_step (fun a b c ha _ hab _ ↦ ha.trans_le hab) fun n hn _ ↦ ?_
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨⟨x, hx, hx_ne, hmr⟩, _⟩ := theorem1_part2_sharp hn hα
  have hG_pos : 0 < geomMean hn₀ x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn₀ hx
  have hlt := meanRatio_snoc_geomMean_gt hn₀ hα hx hx_ne
  have hle := (theorem1_part2 (by omega : 2 < n + 1) hα
    (fun i ↦ (snoc_pos hx hG_pos i).le) (snoc_ne hx_ne _)).1
  exact hmr ▸ hle.trans_lt hlt

/-- **Theorem 2, Part 3 (monotonicity)** (`1 / 2 < α < 1`): `omega3 n α` is strictly increasing on
`{n : ℕ | 2 < n ∧ (n : ℝ) < 1 / (1 - α)}`. -/
theorem theorem2_part3_strictMono {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    StrictMonoOn (fun n : ℕ ↦ omega3 n α) {n : ℕ | 2 < n ∧ (n : ℝ) < 1 / (1 - α)} := by
  refine strictMonoOn_of_nat_step
    (fun a b c ha hc hab hbc ↦ ⟨ha.1.trans_le hab,
      lt_of_le_of_lt (Nat.cast_le.mpr hbc) hc.2⟩)
    fun n hn hn1 ↦ ?_
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn.1
  obtain ⟨_, ⟨x, hx, hx_ne, hmr⟩⟩ := theorem1_part3_sharp hn.1 hα1 hα2 hn.2
  have hG_pos : 0 < geomMean hn₀ x := by rw [geomMean_apply]; exact Real.powerMean_pos 0 hn₀ hx
  have hlt := meanRatio_snoc_geomMean_lt hn₀ (by linarith) hα2 hx hx_ne
  have hle := (theorem1_part3 (by omega : 2 < n + 1) hα1 hα2 hn1.2
    (fun i ↦ (snoc_pos hx hG_pos i).le) (snoc_ne hx_ne _)).2
  exact hmr ▸ hlt.trans_le hle

/-- **Theorem 2, Part 4 (monotonicity)** (`0 < α < 1 / 2`): `omega4 n α` is strictly decreasing on
`{n : ℕ | 2 < n ∧ (n : ℝ) < 1 / α}`. -/
theorem theorem2_part4_strictAnti {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2) :
    StrictAntiOn (fun n : ℕ ↦ omega4 n α) {n : ℕ | 2 < n ∧ (n : ℝ) < 1 / α} := by
  refine strictAntiOn_of_nat_step
    (fun a b c ha hc hab hbc ↦ ⟨ha.1.trans_le hab,
      lt_of_le_of_lt (Nat.cast_le.mpr hbc) hc.2⟩)
    fun n hn hn1 ↦ ?_
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn.1
  obtain ⟨⟨x, hx, hx_ne, hmr⟩, _⟩ := theorem1_part5_sharp hn.1 hα1 hα2 hn.2
  have hP_pos : 0 < Real.powerMean (α : EReal) hn₀ x := Real.powerMean_pos _ hn₀ hx
  have hlt := meanRatio_snoc_powerMean_lt hn₀ hα1 (by linarith) hx hx_ne
  have hle := (theorem1_part5 (by omega : 2 < n + 1) hα1 hα2 hn1.2
    (fun i ↦ (snoc_pos hx hP_pos i).le) (snoc_ne hx_ne _)).1
  exact hmr ▸ hle.trans_lt hlt

/-- **Theorem 2, Part 2 (convergence)** (`1 < α`): `omega2 n α → 0` as `n → ∞`. -/
theorem theorem2_part2_tendsto {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ omega2 n α) atTop (𝓝 0) := by
  have h_neg : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hα)).mpr hα)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / α - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop h_neg).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ congrArg ((n : ℝ) ^ ·) (by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨_, _, _, _, hneg, _, _⟩ := nu2_attained hn hα
    rw [omega2_def]; exact div_nonneg_of_nonpos hneg.le (by linarith)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (omega2_lt_pow hn hα).le

private noncomputable def testSeq (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) + 1 = n then (n : ℝ)⁻¹ else 1

private lemma testSeq_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < testSeq n i := by
  intro i; dsimp only [testSeq]; split_ifs
  · exact inv_pos.mpr (Nat.cast_pos.mpr hn)
  · exact zero_lt_one

private lemma testSeq_ne {n : ℕ} (hn : 1 < n) : ∃ i j, testSeq n i ≠ testSeq n j := by
  refine ⟨⟨0, Nat.zero_lt_of_lt hn⟩, ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩, ?_⟩
  dsimp only [testSeq]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hn)).ne'

private lemma testSeq_sum_map {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (testSeq n i) = ((n : ℝ) - 1) * g 1 + g ((n : ℝ)⁻¹) := by
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ g (testSeq n i))
    (Finset.mem_univ i₀)).symm
  have hval₀ : g (testSeq n i₀) = g ((n : ℝ)⁻¹) := by
    dsimp only [testSeq, i₀]; rw [ite_eq_left_iff.mpr (by omega)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, g (testSeq n i) = ((n : ℝ) - 1) * g 1 := by
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, g (testSeq n i) =
        ∑ _i ∈ Finset.univ.erase i₀, g 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      dsimp only [testSeq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [i₀]; omega)) hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hsplit, hval₀, hrest, add_comm]

private lemma arithMean_testSeq {n : ℕ} (hn : 0 < n) :
    arithMean hn (testSeq n) = 1 - (n : ℝ)⁻¹ + ((n : ℝ) ^ 2)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [arithMean_eq_sum_div,
    show ∑ i : Fin n, testSeq n i = ∑ i : Fin n, id (testSeq n i) from rfl,
    testSeq_sum_map hn id]
  dsimp only [id_eq]; field_simp [hn0]

private lemma geomMean_testSeq {n : ℕ} (hn : 0 < n) :
    geomMean hn (testSeq n) = Real.exp (-Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hprod : ∏ i : Fin n, testSeq n i = (n : ℝ)⁻¹ := by
    have hsplit := (Finset.mul_prod_erase Finset.univ (testSeq n) (Finset.mem_univ i₀)).symm
    have hval₀ : testSeq n i₀ = (n : ℝ)⁻¹ := by
      dsimp [testSeq, i₀]; rw [ite_eq_left_iff.mpr (by omega)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, testSeq n i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      dsimp [testSeq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [i₀]; omega)) hne]
    rw [hsplit, hval₀, hrest, mul_one]
  rw [geomMean_eq_prod_rpow, hprod, Real.rpow_def_of_pos (inv_pos.mpr hn_pos), Real.log_inv]
  ring_nf

private lemma harmMean_testSeq {n : ℕ} (hn : 0 < n) :
    harmMean hn (testSeq n) = (n : ℝ) / (2 * (n : ℝ) - 1) := by
  rw [harmMean_eq_div_sum_inv hn (testSeq_pos hn), testSeq_sum_map hn Inv.inv,
    inv_one, mul_one, inv_inv]
  congr 1; ring

private lemma powerMean_testSeq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α < 0) :
    Real.powerMean (α : EReal) hn (testSeq n) =
      (1 + ((n : ℝ) ^ (-α) - 1) / (n : ℝ)) ^ (1 / α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.powerMean_coe_of_pos hα.ne hn (testSeq_pos hn), testSeq_sum_map hn (· ^ α),
    Real.one_rpow, mul_one, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  congr 1; field_simp [hn_pos.ne']; ring

private lemma bernoulli_rpow_ge {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) :
    1 + p * u ≤ (1 + u) ^ p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ p) (Set.Icc 0 u) :=
    ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 u,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) (p * (1 + t) ^ (p - 1)) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (Or.inl h1.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hu_pos hcont hderiv
  have hge1 : 1 ≤ (1 + c) ^ (p - 1) := Real.one_le_rpow (by linarith [hc.1]) (by linarith)
  have hmul : p ≤ p * (1 + c) ^ (p - 1) := by
    calc p = p * 1 := (mul_one p).symm
      _ ≤ p * (1 + c) ^ (p - 1) := mul_le_mul_of_nonneg_left hge1 (by linarith)
  rw [sub_zero, eq_div_iff hu_pos.ne'] at hslope
  have h0 : (1 + (0 : ℝ)) ^ p = 1 := by simp
  rw [h0] at hslope; nlinarith

private lemma tendsto_log_div_rpow_nat {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ β) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- **Theorem 2, Part 1 (convergence)** (`α < 0`): `omega1 n α → 0` as `n → ∞`. -/
theorem theorem2_part1_tendsto {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ omega1 n α) atTop (𝓝 0) := by
  let aTest (n : ℕ) : ℝ := 1 - (n : ℝ)⁻¹ + ((n : ℝ) ^ 2)⁻¹
  let gTest (n : ℕ) : ℝ := Real.exp (-Real.log (n : ℝ) / (n : ℝ))
  let hTest (n : ℕ) : ℝ := (n : ℝ) / (2 * (n : ℝ) - 1)
  have ha_lim : Tendsto aTest atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [sq] using h1.mul h1
    simpa [aTest] using (tendsto_const_nhds.sub h1).add h2
  have hg_lim : Tendsto gTest atTop (𝓝 1) := by
    have hlog := tendsto_log_div_rpow_nat zero_lt_one
    have harg : Tendsto (fun n : ℕ ↦ -Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div, Real.rpow_one] using hlog.neg
    simpa [gTest, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  have hh_lim : Tendsto hTest atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (2 - (n : ℝ)⁻¹)) atTop (𝓝 (1 / (2 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)) (by norm_num)
    refine (h1.congr' ?_).trans (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [hTest]; field_simp [hn0]
  have hneg1_lim : Tendsto (fun n : ℕ ↦ (aTest n - gTest n) / (hTest n - gTest n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (aTest n - gTest n) / (hTest n - gTest n)) atTop
        (𝓝 ((1 - 1) / (1 / 2 - 1))) := (ha_lim.sub hg_lim).div (hh_lim.sub hg_lim) (by norm_num)
    simpa using hdiv
  rcases lt_trichotomy α (-1) with hα_lt | rfl | hα_gt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg1_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
      have hP_le_H : Real.powerMean (α : EReal) hn₀ (testSeq n) ≤ harmMean hn₀ (testSeq n) := by
        rw [harmMean_apply]
        exact Real.powerMean_le_powerMean (EReal.coe_le_coe_iff.mpr hα_lt.le) hn₀ (testSeq_pos hn₀)
      have hH_lt_G : harmMean hn₀ (testSeq n) < geomMean hn₀ (testSeq n) := by
        rw [harmMean_apply, geomMean_apply]
        exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr (by norm_num)) hn₀
          (testSeq_pos hn₀) (testSeq_ne (lt_trans one_lt_two hn))
      have hAG_pos : 0 < arithMean hn₀ (testSeq n) - geomMean hn₀ (testSeq n) := sub_pos.mpr (by
        rw [geomMean_apply, arithMean_apply]
        exact Real.powerMean_lt_of_ne (EReal.coe_lt_coe_iff.mpr zero_lt_one) hn₀
          (testSeq_pos hn₀) (testSeq_ne (lt_trans one_lt_two hn)))
      have hmr_le : (aTest n - gTest n) / (hTest n - gTest n) ≤ meanRatio α hn₀ (testSeq n) := by
        dsimp only [aTest, gTest, hTest]
        rw [← arithMean_testSeq hn₀, ← geomMean_testSeq hn₀, ← harmMean_testSeq hn₀,
          meanRatio_apply, ← neg_le_neg_iff, ← div_neg, ← div_neg, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_left hAG_pos.le (sub_pos.mpr hH_lt_G)
          (sub_le_sub_left hP_le_H _)
      exact hmr_le.trans (theorem1_part1 hn hα (testSeq_pos hn₀)
        (testSeq_ne (lt_trans one_lt_two hn)))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact (omega1_lt_zero hn hα).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg1_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
      have hmr_eq : (aTest n - gTest n) / (hTest n - gTest n) = meanRatio (-1) hn₀ (testSeq n) := by
        dsimp only [aTest, gTest, hTest]
        rw [← arithMean_testSeq hn₀, ← geomMean_testSeq hn₀, ← harmMean_testSeq hn₀,
          meanRatio_apply, harmMean_apply, show ((-1 : ℝ) : EReal) = (-1 : EReal) from rfl]
      exact hmr_eq.symm ▸ theorem1_part1 hn hα (testSeq_pos hn₀)
        (testSeq_ne (lt_trans one_lt_two hn))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact (omega1_lt_zero hn hα).le
  · let β : ℝ := -α
    have hβ0 : 0 < β := neg_pos.mpr hα
    have hβ1 : β < 1 := by linarith
    have hlim_pos : 0 < (1 - (0 : ℝ)) / (β + 1) - 0 := by simp only [sub_zero]; positivity
    let L (n : ℕ) : ℝ := -Real.log (n : ℝ) / (((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ))
    have hden_lim : Tendsto (fun n : ℕ ↦
        (1 - (n : ℝ) ^ (-β)) / (β + 1) - Real.log (n : ℝ) / (n : ℝ) ^ β)
        atTop (𝓝 ((1 - 0) / (β + 1) - 0)) := by
      have hneg_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-β)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
      exact ((tendsto_const_nhds.sub hneg_pow).div_const (β + 1)).sub
        (tendsto_log_div_rpow_nat hβ0)
    have hL_lim : Tendsto L atTop (𝓝 0) := by
      have hq : Tendsto (fun n : ℕ ↦ -(Real.log (n : ℝ) / (n : ℝ) ^ β) /
          ((1 - (n : ℝ) ^ (-β)) / (β + 1) - Real.log (n : ℝ) / (n : ℝ) ^ β)) atTop (𝓝 0) := by
        have hd : Tendsto (fun n : ℕ ↦ -(Real.log (n : ℝ) / (n : ℝ) ^ β) /
            ((1 - (n : ℝ) ^ (-β)) / (β + 1) - Real.log (n : ℝ) / (n : ℝ) ^ β))
            atTop (𝓝 (-(0 : ℝ) / ((1 - 0) / (β + 1) - 0))) :=
          (tendsto_log_div_rpow_nat hβ0).neg.div hden_lim hlim_pos.ne'
        simpa using hd
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnb_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
      have hneg_eq : (n : ℝ) ^ (-β) = ((n : ℝ) ^ β)⁻¹ := Real.rpow_neg hn_pos.le β
      dsimp only [L]; rw [hneg_eq]; field_simp [hnb_pos.ne']
    have hev_den : ∀ᶠ n : ℕ in atTop,
        0 < ((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ) := by
      have hpos : ∀ᶠ n : ℕ in atTop,
          0 < (1 - (n : ℝ) ^ (-β)) / (β + 1) - Real.log (n : ℝ) / (n : ℝ) ^ β :=
        hden_lim.eventually (Ioi_mem_nhds hlim_pos)
      filter_upwards [hpos, eventually_ge_atTop 2] with n hpn hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnb_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
      have hmul := mul_pos hpn hnb_pos
      rwa [sub_mul, div_mul_eq_mul_div, sub_mul, one_mul, Real.rpow_neg hn_pos.le β,
        inv_mul_cancel₀ hnb_pos.ne', div_mul_cancel₀ _ hnb_pos.ne'] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_den, eventually_ge_atTop 3] with n hden hn
      have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
      set u : ℝ := ((n : ℝ) ^ β - 1) / (n : ℝ)
      have hu_pos : 0 < u := div_pos (sub_pos.mpr (Real.one_lt_rpow hn1 hβ0)) hn_pos
      have hu_lt1 : u < 1 := by
        have hle : (n : ℝ) ^ β ≤ n := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1.le hβ1.le
        rw [div_lt_one hn_pos]; linarith
      have hbern := bernoulli_rpow_ge ((one_lt_div hβ0).mpr hβ1) hu_pos.le
      have hP_le : Real.powerMean (α : EReal) hn₀ (testSeq n) ≤ 1 - u / (β + 1) := by
        have hu_eq : ((n : ℝ) ^ (-α) - 1) / (n : ℝ) = u := rfl
        rw [powerMean_testSeq hn₀ hα, hu_eq,
          show (1 / α : ℝ) = -(1 / β) by dsimp [β]; field_simp, Real.rpow_neg (by positivity)]
        have hinv_le : ((1 + u) ^ (1 / β))⁻¹ ≤ (1 + u / β)⁻¹ :=
          inv_anti₀ (by positivity) (by rwa [one_div_mul_eq_div] at hbern)
        have hstep : (1 + u / β)⁻¹ ≤ 1 - u / (β + 1) := by
          have h_eq : (1 + u / β)⁻¹ = 1 - (u / β) / (1 + u / β) := by
            have hne : 1 + u / β ≠ 0 := by positivity
            field_simp [hne]; ring
          have hden_le : 1 + u / β ≤ (β + 1) / β := by
            have : u / β ≤ 1 / β := div_le_div_of_nonneg_right hu_lt1.le hβ0.le
            linarith [show 1 + 1 / β = (β + 1) / β by field_simp [hβ0.ne']]
          have hdiv_le : u / (β + 1) ≤ (u / β) / (1 + u / β) := by
            rw [show u / (β + 1) = (u / β) / ((β + 1) / β) by
              field_simp [hβ0.ne', (by positivity : β + 1 ≠ 0)]]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
          linarith
        exact hinv_le.trans hstep
      have hG_ge : 1 - Real.log (n : ℝ) / (n : ℝ) ≤ geomMean hn₀ (testSeq n) := by
        rw [geomMean_testSeq hn₀,
          show -Real.log (n : ℝ) / (n : ℝ) = -(Real.log (n : ℝ) / (n : ℝ)) by ring]
        linarith [Real.add_one_le_exp (-(Real.log (n : ℝ) / (n : ℝ)))]
      have hA_le : arithMean hn₀ (testSeq n) ≤ 1 := by
        rw [arithMean_testSeq hn₀]
        have hsq : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ :=
          inv_anti₀ hn_pos (le_self_pow₀ hn1.le (by decide))
        linarith
      have hAG_le : arithMean hn₀ (testSeq n) - geomMean hn₀ (testSeq n) ≤
          Real.log (n : ℝ) / (n : ℝ) := by linarith
      have hGP_ge : (((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ)) / (n : ℝ) ≤
          geomMean hn₀ (testSeq n) - Real.powerMean (α : EReal) hn₀ (testSeq n) := by
        have hsub : (((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ)) / (n : ℝ) =
            u / (β + 1) - Real.log (n : ℝ) / (n : ℝ) := by dsimp only [u]; ring
        linarith
      have hGP_pos : 0 < geomMean hn₀ (testSeq n) - Real.powerMean (α : EReal) hn₀ (testSeq n) :=
        (div_pos hden hn_pos).trans_le hGP_ge
      have hL_eq : L n = -((Real.log (n : ℝ) / (n : ℝ)) /
          ((((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ)) / (n : ℝ))) := by
        dsimp only [L]
        rw [div_div_div_cancel_right₀ hn_pos.ne', neg_div]
      have hmr_eq : meanRatio α hn₀ (testSeq n) =
          -((arithMean hn₀ (testSeq n) - geomMean hn₀ (testSeq n)) /
            (geomMean hn₀ (testSeq n) - Real.powerMean (α : EReal) hn₀ (testSeq n))) := by
        rw [meanRatio_apply, ← neg_sub (geomMean hn₀ (testSeq n))
          (Real.powerMean (α : EReal) hn₀ (testSeq n)), div_neg]
      have hmr_ge : L n ≤ meanRatio α hn₀ (testSeq n) := by
        rw [hL_eq, hmr_eq, neg_le_neg_iff]
        calc (arithMean hn₀ (testSeq n) - geomMean hn₀ (testSeq n)) /
              (geomMean hn₀ (testSeq n) - Real.powerMean (α : EReal) hn₀ (testSeq n))
            ≤ (Real.log (n : ℝ) / (n : ℝ)) /
                (geomMean hn₀ (testSeq n) - Real.powerMean (α : EReal) hn₀ (testSeq n)) :=
              div_le_div_of_nonneg_right hAG_le hGP_pos.le
          _ ≤ (Real.log (n : ℝ) / (n : ℝ)) /
                ((((n : ℝ) ^ β - 1) / (β + 1) - Real.log (n : ℝ)) / (n : ℝ)) :=
              div_le_div_of_nonneg_left
                (div_nonneg (Real.log_nonneg hn1.le) hn_pos.le) (div_pos hden hn_pos) hGP_ge
      exact hmr_ge.trans (theorem1_part1 hn hα (testSeq_pos hn₀)
        (testSeq_ne (lt_trans one_lt_two hn)))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact (omega1_lt_zero hn hα).le

/-! ### 4. Non-vacuity witnesses (`witness_*`) -/

/-- Non-vacuity witness for Theorem 1 Part 1 (`n = 3`, `α = -1`, `x = ![1, 2, 4]`). -/
theorem witness_part1 :
    let n : ℕ := 3
    let α : ℝ := -1
    let x : Fin n → ℝ := ![1, 2, 4]
    2 < n ∧ α < 0 ∧ (∀ i, 0 < x i) ∧ (∃ i j, x i ≠ x j) ∧
      meanRatio α (by decide) x ≤ omega1 n α := by
  intro n α x
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : ∃ i j, x i ≠ x j := ⟨0, 1, by norm_num [x]⟩
  exact ⟨by decide, by norm_num [α], hx, hx_ne,
    theorem1_part1 (by decide) (by norm_num [α]) hx hx_ne⟩

/-- Non-vacuity witness for Theorem 1 Part 2 (`n = 3`, `α = 2`, `x = ![1, 2, 4]`). -/
theorem witness_part2 :
    let n : ℕ := 3
    let α : ℝ := 2
    let x : Fin n → ℝ := ![1, 2, 4]
    2 < n ∧ 1 < α ∧ (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      omega2 n α ≤ meanRatio α (by decide) x ∧
      meanRatio α (by decide) x ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) := by
  intro n α x
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : ∃ i j, x i ≠ x j := ⟨0, 1, by norm_num [x]⟩
  have h := theorem1_part2 (by decide) (by norm_num [α] : (1 : ℝ) < α) hx hx_ne
  exact ⟨by decide, by norm_num [α], hx, hx_ne, h.1, h.2⟩

/-- Non-vacuity witness for Theorem 1 Part 3 (`n = 3`, `α = 3 / 4`, `x = ![1, 2, 4]`). -/
theorem witness_part3 :
    let n : ℕ := 3
    let α : ℝ := 3 / 4
    let x : Fin n → ℝ := ![1, 2, 4]
    2 < n ∧ 1 / 2 < α ∧ α < 1 ∧ (n : ℝ) < 1 / (1 - α) ∧
      (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) ≤ meanRatio α (by decide) x ∧
      meanRatio α (by decide) x ≤ omega3 n α := by
  intro n α x
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : ∃ i j, x i ≠ x j := ⟨0, 1, by norm_num [x]⟩
  have h := theorem1_part3 (by decide) (by norm_num [α] : 1 / 2 < α)
    (by norm_num [α] : α < 1) (by norm_num [α, n] : (n : ℝ) < 1 / (1 - α)) hx hx_ne
  exact ⟨by decide, by norm_num [α], by norm_num [α], by norm_num [α, n], hx, hx_ne, h.1, h.2⟩

/-- Non-vacuity witness for Theorem 1 Part 4 and its `P_r^r` / AM–GM interpolation corollaries
(both branches: `(n, α) = (3, 2 / 3)` and `(4, 1 / 3)`). -/
theorem witness_part4_and_rpow :
    let x₃ : Fin 3 → ℝ := ![1, 2, 4]
    let x₄ : Fin 4 → ℝ := ![1, 2, 3, 4]
    ((1 / 2 ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 1 ∧ 1 / (1 - (2 / 3 : ℝ)) ≤ (3 : ℝ)) ∧
      ((3 : ℝ) / ((3 : ℝ) - 1)) ^ (1 / (2 / 3 : ℝ) - 1) ≤ meanRatio (2 / 3) (by decide) x₃ ∧
      meanRatio (2 / 3) (by decide) x₃ ≤ (3 : ℝ) ^ (1 / (2 / 3 : ℝ) - 1)) ∧
    ((0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1 / 2 ∧ 1 / (1 / 3 : ℝ) ≤ (4 : ℝ)) ∧
      ((4 : ℝ) / ((4 : ℝ) - 1)) ^ (3 - 1 : ℝ) * arithMean (by decide) x₄ ^ (3 : ℝ) +
          (1 - ((4 : ℝ) / ((4 : ℝ) - 1)) ^ (3 - 1 : ℝ)) * geomMean (by decide) x₄ ^ (3 : ℝ) ≤
        Real.powerMean (3 : EReal) (by decide) x₄ ^ (3 : ℝ)) := by
  intro x₃ x₄
  have hx₃ : ∀ i, 0 ≤ x₃ i := fun i ↦ by fin_cases i <;> norm_num [x₃]
  have hx₄ : ∀ i, 0 ≤ x₄ i := fun i ↦ by fin_cases i <;> norm_num [x₄]
  have hx₃_ne : ∃ i j, x₃ i ≠ x₃ j := ⟨0, 1, by norm_num [x₃]⟩
  have h1 : 1 / 2 ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 1 ∧ 1 / (1 - (2 / 3 : ℝ)) ≤ (3 : ℝ) := by
    norm_num
  have h2 : 0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1 / 2 ∧ 1 / (1 / 3 : ℝ) ≤ (4 : ℝ) := by norm_num
  have ht4 := theorem1_part4 (by decide) (.inl h1) hx₃ hx₃_ne
  have hrp : ((4 : ℝ) / ((4 : ℝ) - 1)) ^ (3 - 1 : ℝ) * arithMean (by decide) x₄ ^ (3 : ℝ) +
      (1 - ((4 : ℝ) / ((4 : ℝ) - 1)) ^ (3 - 1 : ℝ)) * geomMean (by decide) x₄ ^ (3 : ℝ) ≤
      Real.powerMean (3 : EReal) (by decide) x₄ ^ (3 : ℝ) := by
    simpa only [Nat.cast_ofNat, show (1 / (1 / 3 : ℝ) : ℝ) = 3 by norm_num,
      show ((3 : ℝ) : EReal) = (3 : EReal) by rfl] using
      (am_gm_rpow_interpolation_part4 (by decide) (.inr h2) hx₄).1
  exact ⟨⟨h1, ht4.1, ht4.2⟩, ⟨h2, hrp⟩⟩

/-- Non-vacuity witness for Theorem 1 Part 5 (`n = 3`, `α = 1 / 4`, `x = ![1, 2, 4]`). -/
theorem witness_part5 :
    let n : ℕ := 3
    let α : ℝ := 1 / 4
    let x : Fin n → ℝ := ![1, 2, 4]
    2 < n ∧ 0 < α ∧ α < 1 / 2 ∧ (n : ℝ) < 1 / α ∧
      (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
      omega4 n α ≤ meanRatio α (by decide) x ∧
      meanRatio α (by decide) x ≤ (n : ℝ) ^ (1 / α - 1) := by
  intro n α x
  have hx : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : ∃ i j, x i ≠ x j := ⟨0, 1, by norm_num [x]⟩
  have h := theorem1_part5 (by decide) (by norm_num [α] : 0 < α)
    (by norm_num [α] : α < 1 / 2) (by norm_num [α, n] : (n : ℝ) < 1 / α) hx hx_ne
  exact ⟨by decide, by norm_num [α], by norm_num [α], by norm_num [α, n], hx, hx_ne, h.1, h.2⟩

/-- Non-vacuity witness for Theorem 2 Parts 3 and 4 showing at least two distinct integer sizes
`n = 3 < 4` satisfy the open domain constraints (`α = 4 / 5` for `ω₃`, `α = 1 / 5` for `ω₄`). -/
theorem witness_theorem2_parts3_4 :
    omega3 3 (4 / 5) < omega3 4 (4 / 5) ∧ omega4 4 (1 / 5) < omega4 3 (1 / 5) := by
  refine ⟨?_, ?_⟩
  · exact theorem2_part3_strictMono (by norm_num) (by norm_num)
      ⟨by decide, by norm_num⟩ ⟨by decide, by norm_num⟩ (by decide)
  · exact theorem2_part4_strictAnti (by norm_num) (by norm_num)
      ⟨by decide, by norm_num⟩ ⟨by decide, by norm_num⟩ (by decide)

end Papers.arxiv_2405_11947

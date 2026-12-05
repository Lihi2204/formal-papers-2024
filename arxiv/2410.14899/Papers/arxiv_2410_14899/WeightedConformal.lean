module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongze Cai, Hansheng Jiang, Xiaocheng Li,
   "Out-of-distribution Robust Optimization", arXiv:2410.14899v1,
   https://arxiv.org/abs/2410.14899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14899.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Conformal Calibration Engine and Leave-One-Out Rank Bounds

Scale/permutation invariance, right-continuous threshold equivalences, measurability, deterministic
weighted leave-one-out rank bounds, product-measure symmetrization, and Lebesgue atomlessness of the
box nonconformity score `tildeEta`.

## Main declarations

- `Papers.arxiv_2410_14899.weightedScoreQuantile_comp_perm`,
  `Papers.arxiv_2410_14899.weightedScoreQuantile_const_mul`,
  `Papers.arxiv_2410_14899.conformalScale_const_mul`,
  `Papers.arxiv_2410_14899.oodBoxUncertaintySet_const_mul`: permutation and positive-scale
  invariance of weighted conformal calibration.
- `Papers.arxiv_2410_14899.weightedScoreQuantile_le_iff`,
  `Papers.arxiv_2410_14899.measurable_weightedScoreQuantile`: threshold equivalence and
  measurability of the weighted calibration quantile.
- `Papers.arxiv_2410_14899.score_le_leaveOneOut_iff`,
  `Papers.arxiv_2410_14899.weighted_discrete_rank_coverage_bound`: deterministic leave-one-out
  weighted rank characterization and finite-sample deviation bound on `(N + 1)` distinct scores.
- `Papers.arxiv_2410_14899.weighted_conformal_coverage_bound`: measure-theoretic finite-sample
  weighted conformal coverage guarantee under atomless scores.
- `Papers.arxiv_2410_14899.volume_tildeEta_eq_zero`: Lebesgue nullity of every level set of
  `tildeEta fHat hHat` on `(ι → ℝ) × (κ → ℝ)`.

## Source correspondence

From `main.tex` (`arXiv:2410.14899v1`):
- Proof of Theorem 1 (`main.tex:979-1061`): `score_le_leaveOneOut_iff`,
  `weighted_discrete_rank_coverage_bound`, `weighted_conformal_coverage_bound`,
  `volume_tildeEta_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14899

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Scale and Permutation Invariance of Weighted Calibration -/

section Invariance

/-- Permutation invariance of `weightedScoreQuantile` with respect to calibration sample order. -/
theorem weightedScoreQuantile_comp_perm {X : Type*} (α : ℝ) {N : ℕ} (w s : X → ℝ)
    (cal : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    weightedScoreQuantile α w s (cal ∘ σ) = weightedScoreQuantile α w s cal := by
  rw [weightedScoreQuantile_def, weightedScoreQuantile_def]
  congr 1
  ext η
  have h1 : ∑ j : Fin N, w (cal (σ j)) = ∑ j : Fin N, w (cal j) :=
    Equiv.sum_comp σ (fun j ↦ w (cal j))
  have h2 : ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal (σ i)) =
      ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i) :=
    Equiv.sum_comp σ (fun i ↦ ({x : X | s x ≤ η}.indicator w) (cal i))
  dsimp only [Set.mem_ofPred_eq, Function.comp_apply]
  rw [h1, h2]

/-- Positive constant rescaling invariance of `weightedScoreQuantile`. -/
theorem weightedScoreQuantile_const_mul {X : Type*} (α : ℝ) {N : ℕ} {c : ℝ} (hc : 0 < c)
    (w s : X → ℝ) (cal : Fin N → X) :
    weightedScoreQuantile α (fun x ↦ c * w x) s cal = weightedScoreQuantile α w s cal := by
  rw [weightedScoreQuantile_def, weightedScoreQuantile_def]
  congr 1
  ext η
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hind : ∀ x : X,
      ({y : X | s y ≤ η}.indicator (fun z ↦ c * w z)) x =
        c * ({y : X | s y ≤ η}.indicator w) x := by
    intro x
    by_cases hx : s x ≤ η <;> simp [hx]
  simp only [hind, ← Finset.mul_sum]
  rw [show α * (c * ∑ j : Fin N, w (cal j)) = c * (α * ∑ j : Fin N, w (cal j)) by ring]
  exact mul_le_mul_iff_right₀ hc

/-- Positive constant rescaling invariance of `conformalScale`. -/
theorem conformalScale_const_mul {ι Z : Type*} (α : ℝ) {N : ℕ} {c : ℝ} (hc : 0 < c)
    (wHat : ((ι → ℝ) × Z) → ℝ) (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z) :
    conformalScale α (fun x ↦ c * wHat x) fHat hHat cal =
      conformalScale α wHat fHat hHat cal := by
  rw [conformalScale_def, conformalScale_def]
  congr 1
  ext η
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hind : ∀ x : (ι → ℝ) × Z,
      ({y : (ι → ℝ) × Z | y.1 ∈ boxUncertaintySet fHat hHat η y.2}.indicator
        (fun z ↦ c * wHat z)) x =
        c * ({y : (ι → ℝ) × Z | y.1 ∈ boxUncertaintySet fHat hHat η y.2}.indicator wHat) x := by
    intro x
    by_cases hx : x ∈ {y : (ι → ℝ) × Z | y.1 ∈ boxUncertaintySet fHat hHat η y.2}
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  simp only [hind, ← Finset.mul_sum]
  rw [show α * (c * ∑ j : Fin N, wHat (cal j)) = c * (α * ∑ j : Fin N, wHat (cal j)) by ring]
  exact mul_le_mul_iff_right₀ hc

/-- Positive constant rescaling invariance of `oodBoxUncertaintySet`. -/
theorem oodBoxUncertaintySet_const_mul {ι Z : Type*} (α : ℝ) {N : ℕ} {c : ℝ} (hc : 0 < c)
    (wHat : ((ι → ℝ) × Z) → ℝ) (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z) (z : Z) :
    oodBoxUncertaintySet α (fun x ↦ c * wHat x) fHat hHat cal z =
      oodBoxUncertaintySet α wHat fHat hHat cal z := by
  rw [oodBoxUncertaintySet_def, oodBoxUncertaintySet_def, conformalScale_const_mul α hc]

end Invariance

/-! ### 2. Threshold Characterization, Measurability, and Discrete Weighted Rank Bound -/

section DiscreteRankBound

/-- Exact right-continuous threshold equivalence for `weightedScoreQuantile` when `N > 0`, `α ≤ 1`,
scores are nonnegative, and weights are positive: for any `t ≥ 0`, `weightedScoreQuantile ≤ t` holds
if and only if the weighted empirical CDF at `t` is at least `α`. -/
theorem weightedScoreQuantile_le_iff {X : Type*} {α : ℝ} (hα1 : α ≤ 1) {N : ℕ} (hN : 0 < N)
    {w s : X → ℝ} (hw : ∀ x, 0 < w x) (hs : ∀ x, 0 ≤ s x) (cal : Fin N → X)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedScoreQuantile α w s cal ≤ t ↔
      α * (∑ j : Fin N, w (cal j)) ≤
        ∑ i : Fin N, ({x : X | s x ≤ t}.indicator w) (cal i) := by
  have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let S : Set ℝ := {η : ℝ | 0 ≤ η ∧
    α * (∑ j : Fin N, w (cal j)) ≤ ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i)}
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hsum_pos : 0 < ∑ j : Fin N, w (cal j) :=
      Finset.sum_pos (fun j _ ↦ hw (cal j)) Finset.univ_nonempty
    let U : Finset (Fin N) := Finset.univ.filter (fun i ↦ t < s (cal i))
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall : ∀ i : Fin N, s (cal i) ≤ t := by
        intro i
        by_contra hgt
        push Not at hgt
        have hmem : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      have hind_all : ∑ i : Fin N, ({x : X | s x ≤ t}.indicator w) (cal i) =
          ∑ i : Fin N, w (cal i) :=
        Finset.sum_congr rfl fun i _ ↦ indicator_of_mem (hall i) w
      have hge : α * (∑ j : Fin N, w (cal j)) ≤ ∑ j : Fin N, w (cal j) := by
        nlinarith [hα1, hsum_pos]
      linarith
    let t' : ℝ := U.inf' hUne (fun i ↦ s (cal i))
    have htt' : t < t' := (Finset.lt_inf'_iff hUne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hle_t' : t' ≤ weightedScoreQuantile α w s cal := by
      let ηMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ s (cal i))
      have hMaxMem : ηMax ∈ S := by
        refine ⟨?_, ?_⟩
        · obtain ⟨i₀⟩ := hFin
          exact (hs (cal i₀)).trans
            (Finset.le_sup' (fun i ↦ s (cal i)) (Finset.mem_univ i₀))
        · have heq : ∑ i : Fin N, ({x : X | s x ≤ ηMax}.indicator w) (cal i) =
              ∑ i : Fin N, w (cal i) :=
            Finset.sum_congr rfl fun i _ ↦
              indicator_of_mem (Finset.le_sup' (fun j ↦ s (cal j)) (Finset.mem_univ i)) w
          rw [heq]
          nlinarith [hα1, hsum_pos]
      rw [weightedScoreQuantile_def]
      refine le_csInf ⟨ηMax, hMaxMem⟩ fun η hη ↦ ?_
      by_contra hηlt
      push Not at hηlt
      have hmono : ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i) ≤
          ∑ i : Fin N, ({x : X | s x ≤ t}.indicator w) (cal i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : s (cal i) ≤ η
        · have hit : s (cal i) ≤ t := by
            by_contra hgt
            push Not at hgt
            have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
            have hge := Finset.inf'_le (fun j ↦ s (cal j)) hiU
            linarith
          rw [indicator_of_mem hi, indicator_of_mem hit]
        · rw [indicator_of_notMem hi]
          by_cases hit : s (cal i) ≤ t
          · rw [indicator_of_mem hit]; exact (hw (cal i)).le
          · rw [indicator_of_notMem hit]
      linarith [hη.2]
    linarith
  · intro hcov
    rw [weightedScoreQuantile_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht, hcov⟩

/-- Nonnegativity of `weightedScoreQuantile` when `N > 0`, `α ≤ 1`, scores are nonnegative, and
weights are positive. -/
theorem weightedScoreQuantile_nonneg {X : Type*} {α : ℝ} (hα1 : α ≤ 1) {N : ℕ} (hN : 0 < N)
    {w s : X → ℝ} (hw : ∀ x, 0 < w x) (hs : ∀ x, 0 ≤ s x) (cal : Fin N → X) :
    0 ≤ weightedScoreQuantile α w s cal := by
  have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let ηMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ s (cal i))
  have hsum_pos : 0 < ∑ j : Fin N, w (cal j) :=
    Finset.sum_pos (fun j _ ↦ hw (cal j)) Finset.univ_nonempty
  have hMaxMem : ηMax ∈ {η : ℝ | 0 ≤ η ∧
      α * (∑ j : Fin N, w (cal j)) ≤
        ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i)} := by
    refine ⟨?_, ?_⟩
    · obtain ⟨i₀⟩ := hFin
      exact (hs (cal i₀)).trans (Finset.le_sup' (fun i ↦ s (cal i)) (Finset.mem_univ i₀))
    · have heq : ∑ i : Fin N, ({x : X | s x ≤ ηMax}.indicator w) (cal i) =
          ∑ i : Fin N, w (cal i) :=
        Finset.sum_congr rfl fun i _ ↦
          indicator_of_mem (Finset.le_sup' (fun j ↦ s (cal j)) (Finset.mem_univ i)) w
      rw [heq]
      nlinarith [hα1, hsum_pos]
  rw [weightedScoreQuantile_def]
  exact le_csInf ⟨ηMax, hMaxMem⟩ fun _ h ↦ h.1

/-- Measurability of `weightedScoreQuantile α w s` when `N > 0`, `α ≤ 1`, `w > 0`, `s ≥ 0`, and
`w` and `s` are measurable. -/
theorem measurable_weightedScoreQuantile {X : Type*} [MeasurableSpace X] {α : ℝ} (hα1 : α ≤ 1)
    {N : ℕ} (hN : 0 < N) {w s : X → ℝ} (hw : ∀ x, 0 < w x) (hs : ∀ x, 0 ≤ s x)
    (hwm : Measurable w) (hsm : Measurable s) :
    Measurable (weightedScoreQuantile α w s : (Fin N → X) → ℝ) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t < 0
  · have hemp : (weightedScoreQuantile α w s : (Fin N → X) → ℝ) ⁻¹' Iic t = ∅ := by
      ext cal
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      have h0 := weightedScoreQuantile_nonneg hα1 hN hw hs cal
      linarith
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at ht
    have hEq : (weightedScoreQuantile α w s : (Fin N → X) → ℝ) ⁻¹' Iic t =
        {cal : Fin N → X | α * (∑ j : Fin N, w (cal j)) ≤
          ∑ i : Fin N, ({x : X | s x ≤ t}.indicator w) (cal i)} := by
      ext cal
      exact weightedScoreQuantile_le_iff hα1 hN hw hs cal ht
    rw [hEq]
    have hL : Measurable (fun cal : Fin N → X ↦ α * ∑ j : Fin N, w (cal j)) :=
      measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ hwm.comp (measurable_pi_apply j))
    have hInd : Measurable ({x : X | s x ≤ t}.indicator w) :=
      hwm.indicator (hsm measurableSet_Iic)
    have hR : Measurable
        (fun cal : Fin N → X ↦ ∑ i : Fin N, ({x : X | s x ≤ t}.indicator w) (cal i)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ hInd.comp (measurable_pi_apply i)
    exact measurableSet_le hL hR

private lemma sum_swap_castSucc_eq_sum_erase {M : Type*} [AddCommMonoid M] {N : ℕ}
    (f : Fin (N + 1) → M) (i : Fin (N + 1)) :
    ∑ k : Fin N, f ((Equiv.swap i (Fin.last N)) (Fin.castSucc k)) =
      ∑ j ∈ Finset.univ.erase i, f j := by
  let τ := Equiv.swap i (Fin.last N)
  refine Finset.sum_bij (fun k _ ↦ τ (Fin.castSucc k)) ?_ ?_ ?_ ?_
  · intro k _
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hEq
    have hlast : τ (Fin.last N) = i := Equiv.swap_apply_right i (Fin.last N)
    have hinj := τ.injective (hEq.trans hlast.symm)
    exact (Fin.castSucc_lt_last k).ne hinj
  · intro k₁ _ k₂ _ hEq
    exact Fin.castSucc_injective N (τ.injective hEq)
  · intro j hj
    rw [Finset.mem_erase] at hj
    have hj' : τ.symm j ≠ Fin.last N := by
      intro hlast
      apply hj.1
      calc j = τ (τ.symm j) := (τ.apply_symm_apply j).symm
        _ = τ (Fin.last N) := by rw [hlast]
        _ = i := Equiv.swap_apply_right i (Fin.last N)
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hj'
    exact ⟨k, Finset.mem_univ k, by rw [hk, τ.apply_symm_apply]⟩
  · intro _ _; rfl

/-- Leave-one-out characterization on `(N + 1)` points: for `α ∈ (0, 1]`, `s (a i)` is covered by
the calibration set formed by the remaining `N` points if and only if the weight of points strictly
below `s (a i)` is strictly less than `α` times the remaining weight. -/
theorem score_le_leaveOneOut_iff {X : Type*} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {N : ℕ} (hN : 0 < N) {w s : X → ℝ} (hw : ∀ x, 0 < w x) (hs : ∀ x, 0 ≤ s x)
    (a : Fin (N + 1) → X) (i : Fin (N + 1)) :
    s (a i) ≤ weightedScoreQuantile α w s
        (fun k : Fin N ↦ a ((Equiv.swap i (Fin.last N)) (Fin.castSucc k))) ↔
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ s (a j) < s (a i)), w (a j) <
        α * ∑ j ∈ Finset.univ.erase i, w (a j) := by
  let cal_i : Fin N → X := fun k ↦ a ((Equiv.swap i (Fin.last N)) (Fin.castSucc k))
  have hFin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hsum_rem : ∑ k : Fin N, w (cal_i k) = ∑ j ∈ Finset.univ.erase i, w (a j) :=
    sum_swap_castSucc_eq_sum_erase (fun j ↦ w (a j)) i
  have hrem_pos : 0 < ∑ j ∈ Finset.univ.erase i, w (a j) := by
    rw [← hsum_rem]
    exact Finset.sum_pos (fun k _ ↦ hw (cal_i k)) Finset.univ_nonempty
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    let L : Finset (Fin (N + 1)) := Finset.univ.filter (fun j ↦ s (a j) < s (a i))
    by_cases hL : L.Nonempty
    · let η₀ : ℝ := L.sup' hL (fun j ↦ s (a j))
      have hη₀_nonneg : 0 ≤ η₀ := by
        obtain ⟨j₀, hj₀⟩ := hL
        exact (hs (a j₀)).trans (Finset.le_sup' (fun j ↦ s (a j)) hj₀)
      have hη₀_lt : η₀ < s (a i) :=
        (Finset.sup'_lt_iff hL).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hcov₀ : α * (∑ k : Fin N, w (cal_i k)) ≤
          ∑ k : Fin N, ({x : X | s x ≤ η₀}.indicator w) (cal_i k) := by
        rw [hsum_rem, sum_swap_castSucc_eq_sum_erase
          (fun j ↦ ({x : X | s x ≤ η₀}.indicator w) (a j)) i]
        have hsub : L ⊆ Finset.univ.erase i := by
          intro j hj
          rw [Finset.mem_erase]
          exact ⟨fun hEq ↦ (hEq ▸ (Finset.mem_filter.mp hj).2).false, Finset.mem_univ j⟩
        have hL_le : ∑ j ∈ L, w (a j) ≤
            ∑ j ∈ Finset.univ.erase i, ({x : X | s x ≤ η₀}.indicator w) (a j) := by
          calc ∑ j ∈ L, w (a j)
              = ∑ j ∈ L, ({x : X | s x ≤ η₀}.indicator w) (a j) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                exact (indicator_of_mem (Finset.le_sup' (fun m ↦ s (a m)) hj) w).symm
            _ ≤ ∑ j ∈ Finset.univ.erase i, ({x : X | s x ≤ η₀}.indicator w) (a j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                  indicator_nonneg (fun _ _ ↦ (hw _).le) _
        exact hge.trans hL_le
      have hq_le := (weightedScoreQuantile_le_iff hα1 hN hw hs cal_i hη₀_nonneg).mpr hcov₀
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have hzero : ∑ j ∈ L, w (a j) = 0 := by rw [hL, Finset.sum_empty]
      have hpos : 0 < α * ∑ j ∈ Finset.univ.erase i, w (a j) := mul_pos hα0 hrem_pos
      linarith
  · intro hlt
    rw [weightedScoreQuantile_def]
    let ηMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ s (cal_i k))
    have hsum_pos : 0 < ∑ k : Fin N, w (cal_i k) :=
      Finset.sum_pos (fun k _ ↦ hw (cal_i k)) Finset.univ_nonempty
    have hMaxMem : ηMax ∈ {η : ℝ | 0 ≤ η ∧
        α * (∑ k : Fin N, w (cal_i k)) ≤
          ∑ k : Fin N, ({x : X | s x ≤ η}.indicator w) (cal_i k)} := by
      refine ⟨?_, ?_⟩
      · obtain ⟨k₀⟩ := hFin
        exact (hs (cal_i k₀)).trans (Finset.le_sup' (fun k ↦ s (cal_i k)) (Finset.mem_univ k₀))
      · have heq : ∑ k : Fin N, ({x : X | s x ≤ ηMax}.indicator w) (cal_i k) =
            ∑ k : Fin N, w (cal_i k) :=
          Finset.sum_congr rfl fun k _ ↦
            indicator_of_mem (Finset.le_sup' (fun m ↦ s (cal_i m)) (Finset.mem_univ k)) w
        rw [heq]
        nlinarith [hα1, hsum_pos]
    refine le_csInf ⟨ηMax, hMaxMem⟩ fun η hη ↦ ?_
    by_contra hηlt
    push Not at hηlt
    have hcov := hη.2
    rw [hsum_rem, sum_swap_castSucc_eq_sum_erase
      (fun j ↦ ({x : X | s x ≤ η}.indicator w) (a j)) i] at hcov
    have hle_L : ∑ j ∈ Finset.univ.erase i, ({x : X | s x ≤ η}.indicator w) (a j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ s (a j) < s (a i)), w (a j) := by
      calc ∑ j ∈ Finset.univ.erase i, ({x : X | s x ≤ η}.indicator w) (a j)
          = ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ s (a j) ≤ η), w (a j) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : s (a j) ≤ η <;> simp [hj]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ s (a j) < s (a i)), w (a j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (hw (a j)).le
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ j, hj.2.trans_lt hηlt⟩
    linarith

private lemma sorted_prefix_sum_deviation {N : ℕ} {α wHi : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : Fin (N + 1) → ℝ} (hu_pos : ∀ k, 0 < u k) (hu_hi : ∀ k, u k ≤ wHi)
    {Pcov : Fin (N + 1) → Prop}
    (hPcov : ∀ k : Fin (N + 1),
      Pcov k ↔
        (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val), u m) <
          α * ((∑ m : Fin (N + 1), u m) - u k)) :
    |∑ k : Fin (N + 1), ({k' : Fin (N + 1) | Pcov k'}.indicator u) k -
        α * ∑ m : Fin (N + 1), u m| ≤ wHi := by
  let S : ℝ := ∑ m : Fin (N + 1), u m
  have hS_pos : 0 < S := Finset.sum_pos (fun m _ ↦ hu_pos m) Finset.univ_nonempty
  let prefixSum : ℕ → ℝ := fun r ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < r), u m
  have hPrefix0 : prefixSum 0 = 0 := by simp [prefixSum]
  have hPrefixFull : prefixSum (N + 1) = S := by
    have hAll : Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < N + 1) = Finset.univ :=
      Finset.filter_true_of_mem fun m _ ↦ m.isLt
    dsimp only [prefixSum, S]
    rw [hAll]
  have hPrefixSucc : ∀ k : Fin (N + 1), prefixSum (k.val + 1) = prefixSum k.val + u k := by
    intro k
    have hIns : Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val + 1) =
        insert k (Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    have hNotMem : k ∉ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val) := by simp
    simp only [prefixSum, hIns, Finset.sum_insert hNotMem]
    ring
  have hPrefixMono : Monotone prefixSum := by
    intro r₁ r₂ hr
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ (hu_pos m).le
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ m, hm.2.trans_le hr⟩
  let R : Finset ℕ := (Finset.range (N + 2)).filter (fun r ↦ prefixSum r < α * S)
  have h0R : 0 ∈ R := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [hPrefix0]; exact mul_pos hα0 hS_pos⟩
  have hNotFullR : N + 1 ∉ R := by
    rw [Finset.mem_filter]
    rintro ⟨_, hlt⟩
    rw [hPrefixFull] at hlt
    nlinarith [hα1, hS_pos]
  let rStar : ℕ := R.max' ⟨0, h0R⟩
  have hrStarMem : rStar ∈ R := Finset.max'_mem R ⟨0, h0R⟩
  have hrStarLt2 : rStar < N + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hrStarMem).1
  have hrStarNe : rStar ≠ N + 1 := fun hEq ↦ hNotFullR (hEq ▸ hrStarMem)
  have hrStarLt : rStar < N + 1 := by omega
  let kStar : Fin (N + 1) := ⟨rStar, hrStarLt⟩
  have hrStar_lt_αS : prefixSum rStar < α * S := (Finset.mem_filter.mp hrStarMem).2
  have hSucc_ge_αS : α * S ≤ prefixSum (rStar + 1) := by
    by_contra hlt
    push Not at hlt
    have hMemSucc : rStar + 1 ∈ R := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hlt⟩
    have hle := Finset.le_max' R (rStar + 1) hMemSucc
    omega
  have hSuccEq : prefixSum (rStar + 1) = prefixSum rStar + u kStar := hPrefixSucc kStar
  have hSum_lb : α * S - wHi ≤
      ∑ k : Fin (N + 1), ({k' : Fin (N + 1) | Pcov k'}.indicator u) k := by
    have hSub : prefixSum rStar ≤
        ∑ k : Fin (N + 1), ({k' : Fin (N + 1) | Pcov k'}.indicator u) k := by
      dsimp only [prefixSum]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hk
      · have hk1 : prefixSum (k.val + 1) < α * S :=
          (hPrefixMono (by omega : k.val + 1 ≤ rStar)).trans_lt hrStar_lt_αS
        have hkCov : Pcov k := by
          rw [hPcov k]
          have hStep := hPrefixSucc k
          have huk_pos := hu_pos k
          nlinarith [hα1]
        rw [indicator_of_mem hkCov]
      · exact indicator_nonneg (fun m _ ↦ (hu_pos m).le) k
    linarith [hSub, hSucc_ge_αS, hSuccEq, hu_hi kStar]
  have hSum_ub : ∑ k : Fin (N + 1), ({k' : Fin (N + 1) | Pcov k'}.indicator u) k ≤
      α * S + wHi := by
    have hSup : ∑ k : Fin (N + 1), ({k' : Fin (N + 1) | Pcov k'}.indicator u) k ≤
        prefixSum (rStar + 1) := by
      dsimp only [prefixSum]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hkCov : Pcov k
      · have hk_lt_αS : prefixSum k.val < α * S := by
          have hk' := (hPcov k).mp hkCov
          have huk_pos := hu_pos k
          nlinarith [hα0]
        have hkR : k.val ∈ R := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hk_lt_αS⟩
        have hkle : k.val < rStar + 1 := Nat.lt_succ_of_le (Finset.le_max' R k.val hkR)
        rw [indicator_of_mem hkCov]
        simp [hkle]
      · rw [indicator_of_notMem hkCov]
        split_ifs
        · exact (hu_pos k).le
        · exact le_rfl
    linarith [hSup, hrStar_lt_αS, hSuccEq, hu_hi kStar]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic discrete weighted leave-one-out coverage bound on `(N + 1)` points with pairwise
distinct nonconformity scores. -/
theorem weighted_discrete_rank_coverage_bound {X : Type*} {α wLo wHi : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 0 < N) {w s : X → ℝ}
    (hw : IsUniformlyBoundedRatio wLo wHi w) (hs : ∀ x, 0 ≤ s x)
    (a : Fin (N + 1) → X) (hInj : Function.Injective (s ∘ a)) :
    |∑ i : Fin (N + 1),
        ({y : Fin (N + 1) → X |
          s (y (Fin.last N)) ≤
            weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))}.indicator
          (fun _ ↦ (1 : ℝ))) (a ∘ Equiv.swap i (Fin.last N)) * w (a i) -
      α * ∑ j : Fin (N + 1), w (a j)| ≤
      (1 / ((N : ℝ) + 1)) * (wHi / wLo) * ∑ j : Fin (N + 1), w (a j) := by
  rcases isUniformlyBoundedRatio_iff.mp hw with ⟨hwLo, hwHi, hwBdd⟩
  have hw_pos : ∀ x, 0 < w x := fun x ↦ hwLo.trans_le (hwBdd x).1
  let σ : Equiv.Perm (Fin (N + 1)) := Tuple.sort (s ∘ a)
  let b : Fin (N + 1) → X := a ∘ σ
  have hStrict : StrictMono (s ∘ b) :=
    (Tuple.monotone_sort (s ∘ a)).strictMono_of_injective (hInj.comp σ.injective)
  let S : ℝ := ∑ m : Fin (N + 1), w (b m)
  have hSa : ∑ j : Fin (N + 1), w (a j) = S := (Equiv.sum_comp σ (fun j ↦ w (a j))).symm
  have hS_lower : ((N : ℝ) + 1) * wLo ≤ S := by
    calc ((N : ℝ) + 1) * wLo
        = ∑ _ : Fin (N + 1), wLo := by simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ m : Fin (N + 1), w (b m) := Finset.sum_le_sum fun m _ ↦ (hwBdd (b m)).1
  let covEvent : Fin (N + 1) → Prop := fun i ↦
    s (a i) ≤ weightedScoreQuantile α w s
      (fun k : Fin N ↦ a ((Equiv.swap i (Fin.last N)) (Fin.castSucc k)))
  have hTerm : ∀ i : Fin (N + 1),
      ({y : Fin (N + 1) → X |
        s (y (Fin.last N)) ≤
          weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))}.indicator
        (fun _ ↦ (1 : ℝ))) (a ∘ Equiv.swap i (Fin.last N)) * w (a i) =
      ({i' : Fin (N + 1) | covEvent i'}.indicator (fun i' ↦ w (a i'))) i := by
    intro i
    have hSwapLast : (a ∘ Equiv.swap i (Fin.last N)) (Fin.last N) = a i := by
      simp [Function.comp_apply, Equiv.swap_apply_right]
    by_cases hi : covEvent i
    · have hmem : (a ∘ Equiv.swap i (Fin.last N)) ∈
          {y : Fin (N + 1) → X |
            s (y (Fin.last N)) ≤
              weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))} := by
        simpa [Set.mem_ofPred_eq, hSwapLast, Function.comp_apply] using hi
      rw [indicator_of_mem hmem, one_mul, indicator_of_mem hi]
    · have hnot : (a ∘ Equiv.swap i (Fin.last N)) ∉
          {y : Fin (N + 1) → X |
            s (y (Fin.last N)) ≤
              weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))} := by
        intro hmem
        exact hi (by simpa [Set.mem_ofPred_eq, hSwapLast, Function.comp_apply] using hmem)
      rw [indicator_of_notMem hnot, zero_mul, indicator_of_notMem hi]
  simp_rw [hTerm, hSa]
  rw [← Equiv.sum_comp σ
    (fun i ↦ ({i' : Fin (N + 1) | covEvent i'}.indicator (fun i' ↦ w (a i'))) i)]
  have hIndComp : ∀ k : Fin (N + 1),
      ({i' : Fin (N + 1) | covEvent i'}.indicator (fun i' ↦ w (a i'))) (σ k) =
        ({k' : Fin (N + 1) | covEvent (σ k')}.indicator (fun k' ↦ w (b k'))) k := by
    intro k
    by_cases hk : covEvent (σ k)
    · rw [indicator_of_mem hk, indicator_of_mem hk]; rfl
    · rw [indicator_of_notMem hk, indicator_of_notMem hk]
  simp_rw [hIndComp]
  have hCovK : ∀ k : Fin (N + 1),
      covEvent (σ k) ↔
        (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val), w (b m)) <
          α * (S - w (b k)) := by
    intro k
    rw [show covEvent (σ k) ↔ _ from score_le_leaveOneOut_iff hα0 hα1.le hN hw_pos hs a (σ k)]
    have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ s (a j) < s (a (σ k))), w (a j) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < k.val), w (b m) := by
      refine Finset.sum_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt : (s ∘ b) (σ.symm j) < (s ∘ b) k := by
          simpa [b, Function.comp_apply] using hj.2
        exact Fin.lt_def.mp (hStrict.lt_iff_lt.mp hlt)
      · intro j₁ _ j₂ _ hEq
        exact σ.symm.injective hEq
      · intro m hm
        rw [Finset.mem_filter] at hm
        refine ⟨σ m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply m⟩
        exact hStrict (Fin.lt_def.mpr hm.2)
      · intro j _; simp [b]
    have hRem : ∑ j ∈ Finset.univ.erase (σ k), w (a j) = S - w (b k) := by
      have hAdd := Finset.add_sum_erase Finset.univ (fun j ↦ w (a j)) (Finset.mem_univ (σ k))
      rw [hSa] at hAdd
      dsimp only [b, Function.comp_apply]
      linarith
    rw [hL, hRem]
  have hDev := sorted_prefix_sum_deviation hα0 hα1 (fun k ↦ hw_pos (b k))
    (fun k ↦ (hwBdd (b k)).2) hCovK
  have hwHi_le : wHi ≤ (1 / ((N : ℝ) + 1)) * (wHi / wLo) * S := by
    have hpos_ratio : 0 ≤ (1 / ((N : ℝ) + 1)) * (wHi / wLo) :=
      mul_nonneg (by positivity) (div_nonneg hwHi.le hwLo.le)
    calc wHi
        = (1 / ((N : ℝ) + 1)) * (wHi / wLo) * (((N : ℝ) + 1) * wLo) := by
          field_simp [hwLo.ne']
      _ ≤ (1 / ((N : ℝ) + 1)) * (wHi / wLo) * S :=
          mul_le_mul_of_nonneg_left hS_lower hpos_ratio
  exact hDev.trans hwHi_le

end DiscreteRankBound

/-! ### 3. Measure-Theoretic Weighted Conformal Coverage and Box Atomlessness -/

section MeasureCoverage

private lemma ae_injective_comp_of_atomless {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {s : X → ℝ} (hsm : Measurable s)
    (hatom : ∀ t : ℝ, P {x : X | s x = t} = 0) (N : ℕ) :
    ∀ᵐ a ∂(Measure.pi fun _ : Fin (N + 1) ↦ P), Function.Injective (s ∘ a) := by
  classical
  have hCompl : {a : Fin (N + 1) → X | ¬ Function.Injective (s ∘ a)} ⊆
      ⋃ i : Fin (N + 1), ⋃ j : Fin (N + 1),
        if j = i then (∅ : Set (Fin (N + 1) → X))
        else {a : Fin (N + 1) → X | s (a i) = s (a j)} := by
    intro a ha
    dsimp only [Set.mem_ofPred_eq, Function.Injective, Function.comp_apply] at ha
    push Not at ha
    obtain ⟨i, j, heq, hne⟩ := ha
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    have hji : j ≠ i := hne.symm
    simp [hji, heq]
  rw [ae_iff]
  refine measure_mono_null hCompl ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
  split_ifs with hji
  · exact measure_empty
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact absurd (Fin.ext (by omega)) hji
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ P) i
      let pairSet : Set (X × (Fin N → X)) := {p | s p.1 = s (p.2 k)}
      have hPairMeas : MeasurableSet pairSet :=
        measurableSet_eq_fun (hsm.comp measurable_fst)
          (hsm.comp ((measurable_pi_apply k).comp measurable_snd))
      have hPre : {a : Fin (N + 1) → X | s (a i) = s (a (i.succAbove k))} =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) i) ⁻¹' pairSet := by
        ext a; rfl
      rw [hPre, hmp.measure_preimage hPairMeas.nullMeasurableSet,
        Measure.prod_apply_symm hPairMeas]
      have hSlice : ∀ b : Fin N → X, P ((fun u : X ↦ (u, b)) ⁻¹' pairSet) = 0 :=
        fun b ↦ hatom (s (b k))
      simp [hSlice]

private lemma prod_withDensity_cov_eq_integral {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {α wHi : ℝ} (hα1 : α < 1) {N : ℕ} (hN : 0 < N)
    {w s : X → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_hi : ∀ x, w x ≤ wHi) (hwHi_pos : 0 < wHi)
    (hwm : Measurable w) (hs : ∀ x, 0 ≤ s x) (hsm : Measurable s) :
    ((Measure.pi fun _ : Fin N ↦ P).prod
        (P.withDensity (fun x ↦ ENNReal.ofReal (w x)))).real
        {p : (Fin N → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} =
      ∫ y : Fin (N + 1) → X,
        ({z : Fin (N + 1) → X |
          s (z (Fin.last N)) ≤
            weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))}.indicator
          (fun _ ↦ (1 : ℝ))) y * w (y (Fin.last N))
        ∂(Measure.pi fun _ : Fin (N + 1) ↦ P) := by
  let piN := Measure.pi fun _ : Fin N ↦ P
  let piSucc := Measure.pi fun _ : Fin (N + 1) ↦ P
  let Q := P.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc (∫⁻ x, ENNReal.ofReal (w x) ∂P)
        ≤ ∫⁻ _ : X, ENNReal.ofReal wHi ∂P :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hw_hi x)
      _ = ENNReal.ofReal wHi := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  let CovSet : Set ((Fin N → X) × X) := {p | s p.2 ≤ weightedScoreQuantile α w s p.1}
  have hCovMeas : MeasurableSet CovSet :=
    measurableSet_le (hsm.comp measurable_snd)
      ((measurable_weightedScoreQuantile hα1.le hN hw_pos hs hwm hsm).comp measurable_fst)
  let indCov : (Fin N → X) × X → ℝ := CovSet.indicator 1
  have hIndMeas : Measurable indCov := measurable_const.indicator hCovMeas
  have hIndIntQ : Integrable indCov (piN.prod Q) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hIndMeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p ∈ CovSet <;> simp [indCov, hp]
  have hIndWMeas : Measurable (fun p : (Fin N → X) × X ↦ indCov p * w p.2) :=
    hIndMeas.mul (hwm.comp measurable_snd)
  have hIndWIntP : Integrable (fun p : (Fin N → X) × X ↦ indCov p * w p.2) (piN.prod P) := by
    refine Integrable.mono' (integrable_const wHi) hIndWMeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p ∈ CovSet
    · simp only [indCov, indicator_of_mem hp, Pi.one_apply, one_mul, Real.norm_eq_abs,
        abs_of_pos (hw_pos p.2)]
      exact hw_hi p.2
    · simp [indCov, hp, hwHi_pos.le]
  rw [← integral_indicator_one hCovMeas]
  change (∫ p, indCov p ∂(piN.prod Q)) = _
  rw [integral_prod _ hIndIntQ]
  have hInner : ∀ cal : Fin N → X,
      (∫ x, indCov (cal, x) ∂Q) = ∫ x, indCov (cal, x) * w x ∂P := by
    intro cal
    have hae : ∀ᵐ x ∂P, ENNReal.ofReal (w x) < ∞ := ae_of_all P fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal hae]
    refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, mul_comm]
  simp_rw [hInner]
  rw [← integral_prod _ hIndWIntP, ← integral_prod_swap]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ P) (Fin.last N)
  rw [← hmp.integral_comp' (fun q : X × (Fin N → X) ↦ indCov q.swap * w q.swap.2)]
  refine integral_congr_ae (ae_of_all piSucc fun y ↦ ?_)
  have hSwapEq :
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) (Fin.last N)) y).swap =
        ((fun j : Fin N ↦ y (Fin.castSucc j)), y (Fin.last N)) := by
    refine Prod.ext ?_ rfl
    ext j
    change y ((Fin.last N).succAbove j) = y j.castSucc
    rw [Fin.succAbove_last]
  dsimp only [indCov, CovSet]
  rw [hSwapEq]
  by_cases hy : s (y (Fin.last N)) ≤
      weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))
  · have h1 : ((fun k : Fin N ↦ y (Fin.castSucc k)), y (Fin.last N)) ∈
        {p : (Fin N → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} := hy
    have h2 : y ∈ {z : Fin (N + 1) → X |
        s (z (Fin.last N)) ≤
          weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))} := hy
    rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply]
  · have h1 : ((fun k : Fin N ↦ y (Fin.castSucc k)), y (Fin.last N)) ∉
        {p : (Fin N → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} := hy
    have h2 : y ∉ {z : Fin (N + 1) → X |
        s (z (Fin.last N)) ≤
          weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))} := hy
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

/-- General finite-sample marginal coverage guarantee for weighted split conformal calibration:
when `(cal, x_new) ~ P^⊗N ⊗ Q` with `Q = P.withDensity w`, `0 < w̲ ≤ w ≤ w̄`, `∫ w dP = 1`, and `s`
nonnegative and `P`-atomless, coverage lies within `1 / (N + 1) * (w̄ / w̲)` of `α`. -/
theorem weighted_conformal_coverage_bound {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {α wLo wHi : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (N : ℕ) {w s : X → ℝ} (hw : IsUniformlyBoundedRatio wLo wHi w) (hwm : Measurable w)
    (hwInt1 : ∫ x, w x ∂P = 1) (hs : ∀ x, 0 ≤ s x) (hsm : Measurable s)
    (hatom : ∀ t : ℝ, P {x : X | s x = t} = 0) :
    |((Measure.pi fun _ : Fin N ↦ P).prod
        (P.withDensity (fun x ↦ ENNReal.ofReal (w x)))).real
        {p : (Fin N → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} - α| ≤
      (1 / ((N : ℝ) + 1)) * (wHi / wLo) := by
  rcases isUniformlyBoundedRatio_iff.mp hw with ⟨hwLo, hwHi, hwBdd⟩
  let piN := Measure.pi fun _ : Fin N ↦ P
  let Q := P.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hw_pos : ∀ x, 0 < w x := fun x ↦ hwLo.trans_le (hwBdd x).1
  have : IsProbabilityMeasure Q := by
    have hEq : Q = approxTestMeasure P w := by simp [Q, approxTestMeasure_def, hwInt1]
    rw [hEq]
    exact isProbabilityMeasure_approxTestMeasure P hw hwm
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure P
    have hRat : 1 ≤ wHi / wLo :=
      (one_le_div hwLo).mpr ((hwBdd x₀).1.trans (hwBdd x₀).2)
    have hProb0 : 0 ≤ (piN.prod Q).real
        {p : (Fin 0 → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} := measureReal_nonneg
    have hProb1 : (piN.prod Q).real
        {p : (Fin 0 → X) × X | s p.2 ≤ weightedScoreQuantile α w s p.1} ≤ 1 := measureReal_le_one
    rw [Nat.cast_zero, zero_add, div_one, one_mul, abs_le]
    exact ⟨by linarith, by linarith⟩
  · let piSucc := Measure.pi fun _ : Fin (N + 1) ↦ P
    let CovSet : Set ((Fin N → X) × X) :=
      {p | s p.2 ≤ weightedScoreQuantile α w s p.1}
    let G : (Fin (N + 1) → X) → ℝ := fun y ↦
      ({z : Fin (N + 1) → X |
        s (z (Fin.last N)) ≤
          weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))}.indicator
        (fun _ ↦ (1 : ℝ))) y * w (y (Fin.last N))
    have hGMeas : Measurable G := by
      have hInitMeas : Measurable
          (fun z : Fin (N + 1) → X ↦ fun k : Fin N ↦ z (Fin.castSucc k)) :=
        Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castSucc k)
      have hSetMeas : MeasurableSet {z : Fin (N + 1) → X |
          s (z (Fin.last N)) ≤
            weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))} :=
        measurableSet_le (hsm.comp (measurable_pi_apply (Fin.last N)))
          ((measurable_weightedScoreQuantile hα1.le hN hw_pos hs hwm hsm).comp hInitMeas)
      exact (measurable_const.indicator hSetMeas).mul (hwm.comp (measurable_pi_apply (Fin.last N)))
    have hProbEqG : (piN.prod Q).real CovSet = ∫ y, G y ∂piSucc :=
      prod_withDensity_cov_eq_integral P hα1 hN hw_pos (fun x ↦ (hwBdd x).2) hwHi hwm hs hsm
    have hSwapInt : ∀ i : Fin (N + 1),
        (∫ y, G (y ∘ Equiv.swap i (Fin.last N)) ∂piSucc) = ∫ y, G y ∂piSucc := by
      intro i
      let τ := Equiv.swap i (Fin.last N)
      have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (N + 1) ↦ X)
        (fun _ : Fin (N + 1) ↦ P) τ
      have hCompPt : ∀ y : Fin (N + 1) → X,
          G (y ∘ Equiv.swap i (Fin.last N)) =
            G (MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) ↦ X) τ y) := by
        intro y
        congr 1
        ext m
        have hm : m = τ (τ m) := (Equiv.swap_apply_self i (Fin.last N) m).symm
        conv_rhs => rw [hm]
        exact (MeasurableEquiv.piCongrLeft_apply_apply τ (β := fun _ ↦ X) y (τ m)).symm
      simp_rw [hCompPt]
      exact hmp.integral_comp' G
    have hCoordInt1 : ∀ j : Fin (N + 1), (∫ a : Fin (N + 1) → X, w (a j) ∂piSucc) = 1 := by
      intro j
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ P) j
      have hCompPt : ∀ a : Fin (N + 1) → X, w (a j) =
          (fun q : X × (Fin N → X) ↦ w q.1)
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) j a) :=
        fun _ ↦ rfl
      have hIntProd : Integrable (fun q : X × (Fin N → X) ↦ w q.1) (P.prod piN) := by
        refine Integrable.mono' (integrable_const wHi)
          (hwm.comp measurable_fst).aestronglyMeasurable ?_
        refine ae_of_all _ fun q ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (hw_pos q.1)]
        exact (hwBdd q.1).2
      simp_rw [hCompPt]
      rw [hmp.integral_comp' (fun q : X × (Fin N → X) ↦ w q.1), integral_prod _ hIntProd]
      simp [hwInt1]
    have hWCoordInt : ∀ j : Fin (N + 1), Integrable (fun a : Fin (N + 1) → X ↦ w (a j)) piSucc := by
      intro j
      refine Integrable.mono' (integrable_const wHi)
        (hwm.comp (measurable_pi_apply j)).aestronglyMeasurable ?_
      refine ae_of_all _ fun a ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (hw_pos (a j))]
      exact (hwBdd (a j)).2
    have hGSwapInt : ∀ i : Fin (N + 1),
        Integrable (fun a : Fin (N + 1) → X ↦ G (a ∘ Equiv.swap i (Fin.last N))) piSucc := by
      intro i
      let τ := Equiv.swap i (Fin.last N)
      have hMeas : Measurable (fun a : Fin (N + 1) → X ↦ G (a ∘ τ)) :=
        hGMeas.comp (Measurable.of_eval fun m ↦ measurable_pi_apply (τ m))
      refine Integrable.mono' (integrable_const wHi) hMeas.aestronglyMeasurable ?_
      refine ae_of_all _ fun a ↦ ?_
      have hLast : (a ∘ τ) (Fin.last N) = a i := by simp [τ, Function.comp_apply]
      dsimp only [G]
      rw [hLast]
      by_cases hmem : (a ∘ τ) ∈ {z : Fin (N + 1) → X |
          s (z (Fin.last N)) ≤
            weightedScoreQuantile α w s (fun k : Fin N ↦ z (Fin.castSucc k))}
      · rw [indicator_of_mem hmem, one_mul, Real.norm_eq_abs, abs_of_pos (hw_pos (a i))]
        exact (hwBdd (a i)).2
      · rw [indicator_of_notMem hmem, zero_mul, norm_zero]
        exact hwHi.le
    have hSumWInt : Integrable (fun a : Fin (N + 1) → X ↦ ∑ j : Fin (N + 1), w (a j)) piSucc :=
      integrable_finsetSum Finset.univ fun j _ ↦ hWCoordInt j
    have hSumW_val : (∫ a : Fin (N + 1) → X, (∑ j : Fin (N + 1), w (a j)) ∂piSucc) =
        (N : ℝ) + 1 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hWCoordInt j]
      simp [hCoordInt1, Nat.cast_add, Nat.cast_one]
    have hSumG_val : (∫ a : Fin (N + 1) → X,
          (∑ i : Fin (N + 1), G (a ∘ Equiv.swap i (Fin.last N))) ∂piSucc) =
        ((N : ℝ) + 1) * (piN.prod Q).real CovSet := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hGSwapInt i]
      simp_rw [hSwapInt, ← hProbEqG]
      simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]
    let ε : ℝ := (1 / ((N : ℝ) + 1)) * (wHi / wLo)
    have hDiffInt : Integrable (fun a : Fin (N + 1) → X ↦
        (∑ i : Fin (N + 1), G (a ∘ Equiv.swap i (Fin.last N))) -
          α * ∑ j : Fin (N + 1), w (a j)) piSucc :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hGSwapInt i).sub (hSumWInt.const_mul α)
    have hScaledEq : ((N : ℝ) + 1) * ((piN.prod Q).real CovSet - α) =
        ∫ a : Fin (N + 1) → X,
          ((∑ i : Fin (N + 1), G (a ∘ Equiv.swap i (Fin.last N))) -
            α * ∑ j : Fin (N + 1), w (a j)) ∂piSucc := by
      rw [integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hGSwapInt i)
        (hSumWInt.const_mul α), integral_const_mul, hSumG_val, hSumW_val]
      ring
    have hae_bound : ∀ᵐ a ∂piSucc,
        |(∑ i : Fin (N + 1), G (a ∘ Equiv.swap i (Fin.last N))) -
          α * ∑ j : Fin (N + 1), w (a j)| ≤ ε * ∑ j : Fin (N + 1), w (a j) := by
      filter_upwards [ae_injective_comp_of_atomless P hsm hatom N] with a hInj
      have hG_rewrite : ∀ i : Fin (N + 1),
          G (a ∘ Equiv.swap i (Fin.last N)) =
            ({y : Fin (N + 1) → X |
              s (y (Fin.last N)) ≤
                weightedScoreQuantile α w s (fun k : Fin N ↦ y (Fin.castSucc k))}.indicator
              (fun _ ↦ (1 : ℝ))) (a ∘ Equiv.swap i (Fin.last N)) * w (a i) := by
        intro i
        dsimp only [G]
        rw [Function.comp_apply, Equiv.swap_apply_right]
      simp_rw [hG_rewrite]
      exact weighted_discrete_rank_coverage_bound hα0 hα1 hN hw hs a hInj
    have hPosN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hAbsScaled : ((N : ℝ) + 1) * |(piN.prod Q).real CovSet - α| ≤
        ε * ((N : ℝ) + 1) := by
      calc ((N : ℝ) + 1) * |(piN.prod Q).real CovSet - α|
          = |((N : ℝ) + 1) * ((piN.prod Q).real CovSet - α)| := by
            rw [abs_mul, abs_of_pos hPosN1]
        _ = |∫ a, ((∑ i, G (a ∘ Equiv.swap i (Fin.last N))) -
              α * ∑ j, w (a j)) ∂piSucc| := by rw [hScaledEq]
        _ ≤ ∫ a, |(∑ i, G (a ∘ Equiv.swap i (Fin.last N))) -
              α * ∑ j, w (a j)| ∂piSucc := abs_integral_le_integral_abs
        _ ≤ ∫ a, ε * (∑ j : Fin (N + 1), w (a j)) ∂piSucc :=
            integral_mono_ae hDiffInt.abs (hSumWInt.const_mul ε) hae_bound
        _ = ε * ((N : ℝ) + 1) := by rw [integral_const_mul, hSumW_val]
    nlinarith

/-- Every level set `{x | tildeEta fHat hHat x = t}` has Lebesgue measure zero on
`(ι → ℝ) × (κ → ℝ)` whenever `ι` is finite and nonempty, `fHat` and `hHat` are measurable, and
`hHat` has positive coordinates. -/
theorem volume_tildeEta_eq_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {fHat hHat : (κ → ℝ) → (ι → ℝ)} (hf : Measurable fHat) (hh_meas : Measurable hHat)
    (hh_pos : ∀ z k, 0 < hHat z k) (t : ℝ) :
    (volume : Measure ((ι → ℝ) × (κ → ℝ))) {x | tildeEta fHat hHat x = t} = 0 := by
  have hSub : {x : (ι → ℝ) × (κ → ℝ) | tildeEta fHat hHat x = t} ⊆
      ⋃ k : ι,
        ({x : (ι → ℝ) × (κ → ℝ) | x.1 k = fHat x.2 k + t * hHat x.2 k} ∪
          {x : (ι → ℝ) × (κ → ℝ) | x.1 k = fHat x.2 k - t * hHat x.2 k}) := by
    intro x hx
    rw [Set.mem_ofPred_eq, tildeEta_eq_sup' x (hh_pos x.2)] at hx
    obtain ⟨k, _, hkEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ι ↦ |fHat x.2 j - x.1 j| / hHat x.2 j)
    rw [hx] at hkEq
    have hAbs : |x.1 k - fHat x.2 k| = t * hHat x.2 k := by
      rw [abs_sub_comm]
      exact (div_eq_iff (hh_pos x.2 k).ne').mp hkEq.symm
    rcases eq_or_eq_neg_of_abs_eq hAbs with hPlus | hMinus
    · exact mem_iUnion.mpr ⟨k, Or.inl (show x.1 k = fHat x.2 k + t * hHat x.2 k by linarith)⟩
    · exact mem_iUnion.mpr ⟨k, Or.inr (show x.1 k = fHat x.2 k - t * hHat x.2 k by linarith)⟩
  have hHyperNull : ∀ (k : ι) (g : (κ → ℝ) → ℝ), Measurable g →
      (volume : Measure ((ι → ℝ) × (κ → ℝ))) {x | x.1 k = g x.2} = 0 := by
    intro k g hg
    have hMeasH : MeasurableSet {x : (ι → ℝ) × (κ → ℝ) | x.1 k = g x.2} :=
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst) (hg.comp measurable_snd)
    change ((volume : Measure (ι → ℝ)).prod (volume : Measure (κ → ℝ)))
        {x | x.1 k = g x.2} = 0
    rw [Measure.prod_apply_symm hMeasH]
    have hSlice : ∀ z : κ → ℝ, (volume : Measure (ι → ℝ)) {c : ι → ℝ | c k = g z} = 0 := by
      intro z
      classical
      have hPi : ({c : ι → ℝ | c k = g z} : Set (ι → ℝ)) =
          Set.pi Set.univ (fun j : ι ↦ if j = k then {g z} else Set.univ) := by
        ext c
        simp only [Set.mem_ofPred_eq, mem_univ_pi]
        exact ⟨fun h j ↦ by split_ifs with hjk <;> simp [hjk, h],
          fun h ↦ by simpa using h k⟩
      rw [hPi, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    simp [hSlice]
  refine measure_mono_null hSub (measure_iUnion_null fun k ↦ measure_union_null ?_ ?_)
  · have hfk : Measurable (fun z : κ → ℝ ↦ fHat z k) := (measurable_pi_apply k).comp hf
    have hhk : Measurable (fun z : κ → ℝ ↦ hHat z k) := (measurable_pi_apply k).comp hh_meas
    exact hHyperNull k (fun z ↦ fHat z k + t * hHat z k) (hfk.add (measurable_const.mul hhk))
  · have hfk : Measurable (fun z : κ → ℝ ↦ fHat z k) := (measurable_pi_apply k).comp hf
    have hhk : Measurable (fun z : κ → ℝ ↦ hHat z k) := (measurable_pi_apply k).comp hh_meas
    exact hHyperNull k (fun z ↦ fHat z k - t * hHat z k) (hfk.sub (measurable_const.mul hhk))

end MeasureCoverage

end Papers.arxiv_2410_14899

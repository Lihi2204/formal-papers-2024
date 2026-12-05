module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v1), https://arxiv.org/abs/2403.10751v1, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10751.PowerBlast

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discrete $2^K$-PAM Index-Difference Distributions for PowerBlast

Formalization of the integer PAM index-difference error $U = \hat{M} - M$ produced after Phase 1
of the PowerBlast scheme (Section IV, `powerblast.tex`, Algorithm 2, line 41, and Theorem 1,
Eqs. (13)–(17)) from Ankireddy, Narayanan, and Kim, *LightCode: Light Analytical and Neural Codes
for Channels with Feedback* (`arXiv:2403.10751v1`).

## Main declarations

- **Integer PAM index difference and measurability**: `pamIndexDiff`, `pamIndexDiff_def`,
  `pamIndexDiff_bpsk_mem`, `measurable_pamIndexDiff` (built on upstream
  `InformationTheory.measurableSet_pamNearestIndex_ne` and
  `InformationTheory.measurable_pamNearestIndex`).
- **Exact BPSK (`K = 1`) symmetric ternary distribution**: `pamIndexDiff_bpsk_prob_pos_one_eq`,
  `pamIndexDiff_bpsk_prob_neg_one_eq`, `pamIndexDiff_bpsk_prob_zero_eq`,
  `powerBlast_bpsk_phase1_indexDiff_probs` (MVUE Phase 1), and
  `powerBlast_bpsk_lmmse_phase1_indexDiff_probs` (Algorithm 2 LMMSE Phase 1).
- **General $2^K$-PAM index-difference averages**: `pamIndexDiff_avg_zero_eq`,
  `pamIndexDiff_avg_pos_one_le`, `pamIndexDiff_avg_neg_one_le`.
- **Multi-step (`|U| ≥ 2`) error tail for `K ≥ 2`**: `pamIndexDiffGeTwoProb`,
  `pamIndexDiffGeTwoProb_def`, `pamIndexDiffGeTwoProb_eq`, `pamIndexDiffGeTwo_sq_exponent`, and
  `pamIndexDiffGeTwoProb_le` (9x quadratic exponent Chernoff bound).

## Source correspondence

- Section IV (`powerblast.tex`, Algorithm 2 `\label{alg:PB}`, line 41, & Theorem 1, Eqs.
  (13)–(17), line 117): `pamIndexDiff`, `pamIndexDiff_bpsk_mem`,
  `powerBlast_bpsk_phase1_indexDiff_probs`, `powerBlast_bpsk_lmmse_phase1_indexDiff_probs`,
  `pamIndexDiffGeTwoProb`, `pamIndexDiffGeTwoProb_eq`, `pamIndexDiffGeTwo_sq_exponent`,
  `pamIndexDiffGeTwoProb_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

/-- Integer PAM index difference `uDiff = (mHat : ℤ) - (m : ℤ)` between the nearest-neighbor
$2^K$-PAM decision `mHat = pamNearestIndex (2 ^ K) _ y` and the true message index
`m : Fin (2 ^ K)`. -/
noncomputable def pamIndexDiff (K : ℕ) (m : Fin (2 ^ K)) (y : ℝ) : ℤ :=
  (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y : ℤ) - (m : ℤ)

/-- Definitional unfolding of `pamIndexDiff`. -/
theorem pamIndexDiff_def (K : ℕ) (m : Fin (2 ^ K)) (y : ℝ) :
    pamIndexDiff K m y =
      (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y : ℤ) - (m : ℤ) := rfl

/-- For BPSK (`K = 1`, `2 ^ 1 = 2`), the integer PAM index difference `pamIndexDiff 1 m y` lies
in `{-1, 0, 1}` for every message `m : Fin (2 ^ 1)` and every real observation `y : ℝ` with zero
truncation. -/
theorem pamIndexDiff_bpsk_mem (m : Fin (2 ^ 1)) (y : ℝ) :
    pamIndexDiff 1 m y ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [pamIndexDiff_def]
  have hm : m.1 < 2 := m.2
  have hmHat : (InformationTheory.pamNearestIndex (2 ^ 1) (by positivity) y).1 < 2 :=
    (InformationTheory.pamNearestIndex (2 ^ 1) (by positivity) y).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma pamThreshold_mono {M : ℕ} (hM : 2 ≤ M) :
    Monotone (InformationTheory.pamThreshold M) := by
  intro a b hab
  rw [InformationTheory.pamThreshold_def, InformationTheory.pamThreshold_def]
  have hd : 0 ≤ InformationTheory.pamSpacing M := (InformationTheory.pamSpacing_pos hM).le
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

private lemma pamPoint_add_pamSpacing (M : ℕ) (m : Fin M) :
    InformationTheory.pamPoint M m + InformationTheory.pamSpacing M =
      InformationTheory.pamThreshold M m.1 := by
  rw [InformationTheory.pamPoint_def, InformationTheory.pamThreshold_def]
  ring

private lemma pamPoint_sub_pamSpacing {M : ℕ} (m : Fin M) (hm : 0 < m.1) :
    InformationTheory.pamPoint M m - InformationTheory.pamSpacing M =
      InformationTheory.pamThreshold M (m.1 - 1) := by
  have hmR : ((m.1 - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (by omega : m.1 - 1 + 1 = m.1)
  rw [InformationTheory.pamPoint_def, InformationTheory.pamThreshold_def, hmR]
  ring

private lemma pamPoint_add_three_mul_pamSpacing {M : ℕ} (m : Fin M) :
    InformationTheory.pamPoint M m + 3 * InformationTheory.pamSpacing M =
      InformationTheory.pamThreshold M (m.1 + 1) := by
  rw [InformationTheory.pamPoint_def, InformationTheory.pamThreshold_def]
  push_cast
  ring

private lemma pamPoint_sub_three_mul_pamSpacing {M : ℕ} (m : Fin M) (hm : 2 ≤ m.1) :
    InformationTheory.pamPoint M m - 3 * InformationTheory.pamSpacing M =
      InformationTheory.pamThreshold M (m.1 - 2) := by
  have hm2 : ((m.1 - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by
    exact_mod_cast (by omega : m.1 - 2 + 2 = m.1)
  have hmR : ((m.1 - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by linarith
  rw [InformationTheory.pamPoint_def, InformationTheory.pamThreshold_def, hmR]
  ring

private lemma lt_pamNearestIndex_iff {M : ℕ} (hM : 2 ≤ M) (y : ℝ)
    {i : ℕ} (hi : i < M - 1) :
    i < (InformationTheory.pamNearestIndex M (by omega) y).1 ↔
      InformationTheory.pamThreshold M i < y := by
  set mHat := InformationTheory.pamNearestIndex M (by omega) y
  by_cases hm0 : mHat.1 = 0
  · have hm_eq : mHat = ⟨0, by omega⟩ := Fin.ext hm0
    have hy_le : y ≤ InformationTheory.pamThreshold M 0 := by
      rw [← pamPoint_add_pamSpacing M ⟨0, by omega⟩]
      exact (InformationTheory.pamNearestIndex_eq_zero_iff hM y).mp hm_eq
    have hth : InformationTheory.pamThreshold M 0 ≤ InformationTheory.pamThreshold M i :=
      pamThreshold_mono hM (Nat.zero_le i)
    have hnot1 : ¬ (i < mHat.1) := by omega
    have hnot2 : ¬ (InformationTheory.pamThreshold M i < y) := not_lt.mpr (hy_le.trans hth)
    exact iff_of_false hnot1 hnot2
  · by_cases hm_last : mHat.1 = M - 1
    · have hlast : M - 1 < M := Nat.sub_lt (by omega) zero_lt_one
      have hm_eq : mHat = ⟨M - 1, hlast⟩ := Fin.ext hm_last
      have hy_gt : InformationTheory.pamThreshold M (M - 2) < y := by
        have hm_pos : 0 < (⟨M - 1, hlast⟩ : Fin M).1 := by dsimp only; omega
        have hsub := pamPoint_sub_pamSpacing ⟨M - 1, hlast⟩ hm_pos
        have hpred : (⟨M - 1, hlast⟩ : Fin M).1 - 1 = M - 2 := by dsimp only; omega
        rw [hpred] at hsub
        rw [← hsub]
        exact (InformationTheory.pamNearestIndex_eq_last_iff hM y).mp hm_eq
      have hth : InformationTheory.pamThreshold M i ≤ InformationTheory.pamThreshold M (M - 2) :=
        pamThreshold_mono hM (by omega)
      have hyes1 : i < mHat.1 := by omega
      have hyes2 : InformationTheory.pamThreshold M i < y := hth.trans_lt hy_gt
      exact iff_of_true hyes1 hyes2
    · have hltM : mHat.1 < M := mHat.2
      have hm_pos : 0 < mHat.1 := by omega
      have hm_succ : mHat.1 + 1 < M := by omega
      have hinter := (InformationTheory.pamNearestIndex_eq_interior_iff hM mHat hm_pos hm_succ y).mp
        rfl
      rw [pamPoint_sub_pamSpacing mHat hm_pos, pamPoint_add_pamSpacing M mHat] at hinter
      constructor
      · intro him
        exact (pamThreshold_mono hM (by omega : i ≤ mHat.1 - 1)).trans_lt hinter.1
      · intro hy
        by_contra him
        have hle : InformationTheory.pamThreshold M mHat.1 ≤ InformationTheory.pamThreshold M i :=
          pamThreshold_mono hM (not_lt.mp him)
        exact (hinter.2.trans hle).not_gt hy

private lemma gaussianReal_real_Ioi_add {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Ioi (μ + d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv.ne' (μ + d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma gaussianReal_real_Iic_sub {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Iic (μ - d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv.ne' (μ - d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma set_one_le_pamIndexDiff {K : ℕ} (hK : 1 ≤ K) (m : Fin (2 ^ K)) :
    {y : ℝ | 1 ≤ pamIndexDiff K m y} =
      if m.1 + 1 < 2 ^ K then
        Set.Ioi (InformationTheory.pamBinaryPoint K m + InformationTheory.pamScale K)
      else ∅ := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  split_ifs with hm
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, pamIndexDiff_def,
      InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
    rw [pamPoint_add_pamSpacing (2 ^ K) m, ← lt_pamNearestIndex_iff hM y (by omega)]
    omega
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, pamIndexDiff_def]
    have hmHat : (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 < 2 ^ K :=
      (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).2
    omega

private lemma set_pamIndexDiff_le_neg_one {K : ℕ} (hK : 1 ≤ K) (m : Fin (2 ^ K)) :
    {y : ℝ | pamIndexDiff K m y ≤ -1} =
      if 0 < m.1 then
        Set.Iic (InformationTheory.pamBinaryPoint K m - InformationTheory.pamScale K)
      else ∅ := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  split_ifs with hm
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, pamIndexDiff_def,
      InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
    rw [pamPoint_sub_pamSpacing m hm]
    exact (show ((InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 : ℤ) -
          (m.1 : ℤ) ≤ -1 ↔
        (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 ≤ m.1 - 1 by omega).trans
      (not_lt.symm.trans
        ((lt_pamNearestIndex_iff hM y (by omega : m.1 - 1 < 2 ^ K - 1)).not.trans not_lt))
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, pamIndexDiff_def]
    omega

private lemma measurableSet_one_le_pamIndexDiff {K : ℕ} (hK : 1 ≤ K) (m : Fin (2 ^ K)) :
    MeasurableSet {y : ℝ | 1 ≤ pamIndexDiff K m y} := by
  rw [set_one_le_pamIndexDiff hK m]
  split_ifs
  · exact measurableSet_Ioi
  · exact MeasurableSet.empty

private lemma measurableSet_pamIndexDiff_le_neg_one {K : ℕ} (hK : 1 ≤ K) (m : Fin (2 ^ K)) :
    MeasurableSet {y : ℝ | pamIndexDiff K m y ≤ -1} := by
  rw [set_pamIndexDiff_le_neg_one hK m]
  split_ifs
  · exact measurableSet_Iic
  · exact MeasurableSet.empty

private lemma set_two_le_pamIndexDiff {K : ℕ} (hK : 2 ≤ K) (m : Fin (2 ^ K)) :
    {y : ℝ | 2 ≤ pamIndexDiff K m y} =
      if m.1 + 2 < 2 ^ K then
        Set.Ioi (InformationTheory.pamBinaryPoint K m + 3 * InformationTheory.pamScale K)
      else ∅ := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs with hm
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, pamIndexDiff_def,
      InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
    rw [pamPoint_add_three_mul_pamSpacing m, ← lt_pamNearestIndex_iff hM y (by omega)]
    omega
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, pamIndexDiff_def]
    have hmHat : (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 < 2 ^ K :=
      (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).2
    omega

private lemma set_pamIndexDiff_le_neg_two {K : ℕ} (hK : 2 ≤ K) (m : Fin (2 ^ K)) :
    {y : ℝ | pamIndexDiff K m y ≤ -2} =
      if 2 ≤ m.1 then
        Set.Iic (InformationTheory.pamBinaryPoint K m - 3 * InformationTheory.pamScale K)
      else ∅ := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs with hm
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, pamIndexDiff_def,
      InformationTheory.pamBinaryPoint_def, InformationTheory.pamScale_def]
    rw [pamPoint_sub_three_mul_pamSpacing m hm]
    exact (show ((InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 : ℤ) -
          (m.1 : ℤ) ≤ -2 ↔
        (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y).1 ≤ m.1 - 2 by omega).trans
      (not_lt.symm.trans
        ((lt_pamNearestIndex_iff hM y (by omega : m.1 - 2 < 2 ^ K - 1)).not.trans not_lt))
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, pamIndexDiff_def]
    omega

private lemma measurableSet_two_le_pamIndexDiff {K : ℕ} (hK : 2 ≤ K) (m : Fin (2 ^ K)) :
    MeasurableSet {y : ℝ | 2 ≤ pamIndexDiff K m y} := by
  rw [set_two_le_pamIndexDiff hK m]
  split_ifs
  · exact measurableSet_Ioi
  · exact MeasurableSet.empty

/-- Measurability of the integer PAM index difference `pamIndexDiff K m`. -/
@[fun_prop]
theorem measurable_pamIndexDiff (K : ℕ) (m : Fin (2 ^ K)) :
    Measurable (pamIndexDiff K m) := by
  have hfun : pamIndexDiff K m =
      (fun k : Fin (2 ^ K) ↦ (k : ℤ) - (m : ℤ)) ∘
        InformationTheory.pamNearestIndex (2 ^ K) (by positivity) := rfl
  rw [hfun]
  exact Measurable.comp measurable_from_top
    (InformationTheory.measurable_pamNearestIndex (by positivity))

/-! ### Exact BPSK (K = 1) ternary index-difference probabilities -/

/-- For BPSK (`K = 1`) over `gaussianReal (pamBinaryPoint 1 m) v` with `0 < v`, the average
probability of `pamIndexDiff 1 m y = 1` equals `gaussianQ (1 / √(v : ℝ)) / 2`. -/
theorem pamIndexDiff_bpsk_prob_pos_one_eq {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ 1),
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
          {y | pamIndexDiff 1 m y = 1}) / 2 ^ 1 =
      ProbabilityTheory.gaussianQ (1 / √(v : ℝ)) / 2 := by
  have h1 : ∀ m : Fin (2 ^ 1),
      {y : ℝ | pamIndexDiff 1 m y = 1} = {y : ℝ | 1 ≤ pamIndexDiff 1 m y} := by
    intro m
    ext y
    have hmem := pamIndexDiff_bpsk_mem m y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    omega
  simp_rw [h1, set_one_le_pamIndexDiff (by decide : 1 ≤ 1)]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h0 : (0 : Fin (2 ^ 1)).1 + 1 < 2 ^ 1 := by decide
  have h1' : ¬ ((1 : Fin (2 ^ 1)).1 + 1 < 2 ^ 1) := by decide
  simp only [h0, ↓reduceIte, h1', measureReal_empty, add_zero, InformationTheory.pamScale_one,
    gaussianReal_real_Ioi_add hv]
  ring

/-- For BPSK (`K = 1`) over `gaussianReal (pamBinaryPoint 1 m) v` with `0 < v`, the average
probability of `pamIndexDiff 1 m y = -1` equals `gaussianQ (1 / √(v : ℝ)) / 2`. -/
theorem pamIndexDiff_bpsk_prob_neg_one_eq {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ 1),
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
          {y | pamIndexDiff 1 m y = -1}) / 2 ^ 1 =
      ProbabilityTheory.gaussianQ (1 / √(v : ℝ)) / 2 := by
  have h1 :
      ∀ m : Fin (2 ^ 1), {y : ℝ | pamIndexDiff 1 m y = -1} = {y : ℝ | pamIndexDiff 1 m y ≤ -1} := by
    intro m
    ext y
    have hmem := pamIndexDiff_bpsk_mem m y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    omega
  simp_rw [h1, set_pamIndexDiff_le_neg_one (by decide : 1 ≤ 1)]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h0 : ¬ (0 < (0 : Fin (2 ^ 1)).1) := by decide
  have h1' : 0 < (1 : Fin (2 ^ 1)).1 := by decide
  simp only [h0, ↓reduceIte, h1', measureReal_empty, zero_add, InformationTheory.pamScale_one,
    gaussianReal_real_Iic_sub hv]
  ring

/-- For BPSK (`K = 1`) over `gaussianReal (pamBinaryPoint 1 m) v` with `0 < v`, the average
probability of `pamIndexDiff 1 m y = 0` equals `1 - gaussianQ (1 / √(v : ℝ))`. -/
theorem pamIndexDiff_bpsk_prob_zero_eq {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ 1),
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
          {y | pamIndexDiff 1 m y = 0}) / 2 ^ 1 =
      1 - ProbabilityTheory.gaussianQ (1 / √(v : ℝ)) := by
  have hpart : ∀ m : Fin (2 ^ 1),
       (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real {y | pamIndexDiff 1 m y = 0} =
        1 - (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
          {y | pamIndexDiff 1 m y = 1} -
          (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
            {y | pamIndexDiff 1 m y = -1} := by
    intro m
    have huniv :
        {y : ℝ | pamIndexDiff 1 m y = 0}ᶜ =
          {y : ℝ | pamIndexDiff 1 m y = 1} ∪ {y : ℝ | pamIndexDiff 1 m y = -1} := by
      ext y
      have hmem := pamIndexDiff_bpsk_mem m y
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
      omega
    have hdisj :
        Disjoint {y : ℝ | pamIndexDiff 1 m y = 1} {y : ℝ | pamIndexDiff 1 m y = -1} :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_ofPred_eq] at hy1 hy2
        omega
    have hm1 : MeasurableSet {y : ℝ | pamIndexDiff 1 m y = 1} := by
      have heq : {y : ℝ | pamIndexDiff 1 m y = 1} = {y : ℝ | 1 ≤ pamIndexDiff 1 m y} := by
        ext y
        have hmem := pamIndexDiff_bpsk_mem m y
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        omega
      rw [heq]
      exact measurableSet_one_le_pamIndexDiff (by decide) m
    have hm2 : MeasurableSet {y : ℝ | pamIndexDiff 1 m y = -1} := by
      have heq : {y : ℝ | pamIndexDiff 1 m y = -1} = {y : ℝ | pamIndexDiff 1 m y ≤ -1} := by
        ext y
        have hmem := pamIndexDiff_bpsk_mem m y
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        omega
      rw [heq]
      exact measurableSet_pamIndexDiff_le_neg_one (by decide) m
    have hm0 : MeasurableSet {y : ℝ | pamIndexDiff 1 m y = 0} := by
      rw [← compl_compl {y : ℝ | pamIndexDiff 1 m y = 0}, huniv]
      exact (hm1.union hm2).compl
    rw [← compl_compl {y : ℝ | pamIndexDiff 1 m y = 0}, probReal_compl_eq_one_sub hm0.compl,
      huniv, measureReal_union hdisj hm2]
    ring
  simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  have hp := pamIndexDiff_bpsk_prob_pos_one_eq hv
  have hn := pamIndexDiff_bpsk_prob_neg_one_eq hv
  linarith

private lemma measurable_skMvueEstimate_local {K : ℕ} (P vff : ℝ) (D : ℕ) (m : Fin (2 ^ K)) :
    Measurable (skMvueEstimate P vff D m) := by
  have hfun : skMvueEstimate P vff D m =
      fun ω : Fin D → ℝ ↦ InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skMvueNoiseCoeff P vff (D - 1) j.val * ω j :=
    funext (skMvueEstimate_def P vff D m)
  rw [hfun]
  exact measurable_const.add
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

private lemma powerBlast_phase1_var_eq {D : ℕ} (hD : 2 ≤ D) (S : ℝ) :
    InformationTheory.linearFeedbackVarMVUE S (D - 1) = (S * (1 + S) ^ (D - 2))⁻¹ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, D - 1 = r + 1 := ⟨D - 2, by omega⟩
  rw [hr, InformationTheory.linearFeedbackVarMVUE_eq_succ]
  have hr2 : r = D - 2 := by omega
  rw [hr2]

/-- Under `(D - 1)` rounds of MVUE-initialized SK (`skMvueEstimate` on
`awgnNoiseMeasure (D - 1) vff`) for BPSK (`K = 1`), the message-averaged probabilities of
`pamIndexDiff = +1`, `pamIndexDiff = -1`, and `pamIndexDiff = 0` are literally `p₁ / 2`, `p₁ / 2`,
and `1 - p₁` with `p₁ = powerBlastPhase1ErrProb 1 D (P / vff)`. -/
theorem powerBlast_bpsk_phase1_indexDiff_probs {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    let p₁ := powerBlastPhase1ErrProb 1 D (P / vff)
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skMvueEstimate P vff (D - 1) m ω) = 1}) / 2 ^ 1 = p₁ / 2 ∧
      (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skMvueEstimate P vff (D - 1) m ω) = -1}) / 2 ^ 1 = p₁ / 2 ∧
      (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skMvueEstimate P vff (D - 1) m ω) = 0}) / 2 ^ 1 = 1 - p₁ := by
  intro p₁
  have hS : 0 < P / (vff : ℝ) := div_pos hP (NNReal.coe_pos.mpr hvff)
  let v : ℝ≥0 := ⟨InformationTheory.linearFeedbackVarMVUE (P / vff) (D - 1),
    linearFeedbackVarMVUE_nonneg hS (D - 1)⟩
  have hv_pos : 0 < v := by
    rw [← NNReal.coe_pos]
    change 0 < InformationTheory.linearFeedbackVarMVUE (P / vff) (D - 1)
    rw [powerBlast_phase1_var_eq hD (P / vff)]
    positivity
  have hq : ProbabilityTheory.gaussianQ (1 / √(v : ℝ)) = p₁ := by
    have hv_val : (v : ℝ) = ((P / vff) * (1 + P / vff) ^ (D - 2))⁻¹ :=
      powerBlast_phase1_var_eq hD (P / vff)
    dsimp only [p₁]
    rw [powerBlastPhase1ErrProb_def]
    have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 1) = 1 := by norm_num
    have hden : (2 : ℝ) ^ (2 * 1) - 1 = 3 := by norm_num
    rw [hcoeff, one_mul, hden, hv_val, Real.sqrt_inv, one_div, inv_inv]
    congr 2
    ring
  have hmap : ∀ (k : ℤ) (m : Fin (2 ^ 1)),
      (awgnNoiseMeasure (D - 1) vff).real
        {ω | pamIndexDiff 1 m (skMvueEstimate P vff (D - 1) m ω) = k} =
      (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
        {y | pamIndexDiff 1 m y = k} := by
    intro k m
    have hpre : {ω : Fin (D - 1) → ℝ |
        pamIndexDiff 1 m (skMvueEstimate P vff (D - 1) m ω) = k} =
        (skMvueEstimate P vff (D - 1) m) ⁻¹' {y : ℝ | pamIndexDiff 1 m y = k} := rfl
    have hmeas : MeasurableSet {y : ℝ | pamIndexDiff 1 m y = k} :=
      (measurable_pamIndexDiff 1 m) (measurableSet_singleton k)
    rw [hpre, ← map_measureReal_apply (measurable_skMvueEstimate_local P vff (D - 1) m) hmeas,
      skMvue_estimate_law (by omega : 1 ≤ D - 1) hP hvff m]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hmap 1, pamIndexDiff_bpsk_prob_pos_one_eq hv_pos, hq]
  · simp_rw [hmap (-1), pamIndexDiff_bpsk_prob_neg_one_eq hv_pos, hq]
  · simp_rw [hmap 0, pamIndexDiff_bpsk_prob_zero_eq hv_pos, hq]

/-- Under `(D - 1)` rounds of LMMSE-initialized Schalkwijk–Kailath coding
(`skLmmseRescaledEstimate`) for BPSK (`K = 1`), the message-averaged probabilities of
`pamIndexDiff = +1`, `-1`, and `0` equal `p₁ / 2`, `p₁ / 2`, and `1 - p₁` with
`p₁ = powerBlastPhase1LmmseErrProb 1 D (P / vff)`. -/
theorem powerBlast_bpsk_lmmse_phase1_indexDiff_probs {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    let p₁ := powerBlastPhase1LmmseErrProb 1 D (P / vff)
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skLmmseRescaledEstimate P vff (D - 1) m ω) = 1}) / 2 ^ 1 =
        p₁ / 2 ∧
      (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skLmmseRescaledEstimate P vff (D - 1) m ω) = -1}) / 2 ^ 1 =
        p₁ / 2 ∧
      (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure (D - 1) vff).real
          {ω | pamIndexDiff 1 m (skLmmseRescaledEstimate P vff (D - 1) m ω) = 0}) / 2 ^ 1 =
        1 - p₁ := by
  intro p₁
  have hS : 0 < P / (vff : ℝ) := div_pos hP (NNReal.coe_pos.mpr hvff)
  have hpow : 1 < (1 + P / (vff : ℝ)) ^ (D - 1) := one_lt_pow₀ (by linarith) (by omega)
  have hsnr_pos : 0 < (1 + P / (vff : ℝ)) ^ (D - 1) - 1 := sub_pos.mpr hpow
  let v : ℝ≥0 := ⟨((1 + P / (vff : ℝ)) ^ (D - 1) - 1)⁻¹, inv_nonneg.mpr hsnr_pos.le⟩
  have hv_pos : 0 < v := inv_pos.mpr hsnr_pos
  have hq : ProbabilityTheory.gaussianQ (1 / √(v : ℝ)) = p₁ := by
    dsimp only [p₁]
    rw [powerBlastPhase1LmmseErrProb_def]
    have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 1) = 1 := by norm_num
    have hden : (2 : ℝ) ^ (2 * 1) - 1 = 3 := by norm_num
    change gaussianQ (1 / √(((1 + P / (vff : ℝ)) ^ (D - 1) - 1)⁻¹)) = _
    rw [hcoeff, one_mul, hden, Real.sqrt_inv, one_div, inv_inv]
    congr 2
    ring
  have hmap : ∀ (k : ℤ) (m : Fin (2 ^ 1)),
      (awgnNoiseMeasure (D - 1) vff).real
        {ω | pamIndexDiff 1 m (skLmmseRescaledEstimate P vff (D - 1) m ω) = k} =
      (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v).real
        {y | pamIndexDiff 1 m y = k} := by
    intro k m
    have hpre : {ω : Fin (D - 1) → ℝ |
        pamIndexDiff 1 m (skLmmseRescaledEstimate P vff (D - 1) m ω) = k} =
        (skLmmseRescaledEstimate P vff (D - 1) m) ⁻¹' {y : ℝ | pamIndexDiff 1 m y = k} := rfl
    have hmeas : MeasurableSet {y : ℝ | pamIndexDiff 1 m y = k} :=
      (measurable_pamIndexDiff 1 m) (measurableSet_singleton k)
    rw [hpre, ← map_measureReal_apply (measurable_skLmmseRescaledEstimate P vff (D - 1) m) hmeas,
      skLmmse_rescaled_estimate_law (by omega : 1 ≤ D - 1) hP hvff m]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hmap 1, pamIndexDiff_bpsk_prob_pos_one_eq hv_pos, hq]
  · simp_rw [hmap (-1), pamIndexDiff_bpsk_prob_neg_one_eq hv_pos, hq]
  · simp_rw [hmap 0, pamIndexDiff_bpsk_prob_zero_eq hv_pos, hq]

/-! ### General 2^K-PAM index-difference averages and multi-step tail (|U| ≥ 2) -/

/-- For any `K ≥ 1` and `0 < v`, the average probability of `pamIndexDiff K m y = 0` equals
`1 - 2 * (1 - 2⁻¹ ^ K) * gaussianQ (pamScale K / √v)`. -/
theorem pamIndexDiff_avg_zero_eq {K : ℕ} (hK : 1 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = 0}) / 2 ^ K =
      1 - 2 * (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hcomp : ∀ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = 0} =
        1 - (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := by
    intro m
    have heq : {y : ℝ | pamIndexDiff K m y = 0} =
        {y : ℝ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m}ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, not_not, pamIndexDiff_def,
        Fin.ext_iff]
      omega
    rw [heq, probReal_compl_eq_one_sub
      (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)]
  simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, sub_div]
  have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
  push_cast
  rw [div_self h2K, InformationTheory.pamBinarySymbolErrProb_eq_gaussianQ hK hv]

/-- For any `K ≥ 1` and `0 < v`, the average probability of `pamIndexDiff K m y = 1` is at most
`(1 - 2⁻¹ ^ K) * gaussianQ (pamScale K / √v)`. -/
theorem pamIndexDiff_avg_pos_one_le {K : ℕ} (hK : 1 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = 1}) / 2 ^ K ≤
      (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hsub : ∀ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | pamIndexDiff K m y = 1} ≤
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | 1 ≤ pamIndexDiff K m y} :=
    fun m ↦ measureReal_mono (fun y hy ↦ by simp only [Set.mem_ofPred_eq] at hy ⊢; omega)
      (measure_ne_top _ _)
  have hsum1 :
      (∑ m : Fin (2 ^ K),
          (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
            {y | 1 ≤ pamIndexDiff K m y}) / 2 ^ K =
        (1 - (2 : ℝ)⁻¹ ^ K) *
          ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
    simp_rw [set_one_le_pamIndexDiff hK]
    set q := ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ))
    have hterm : ∀ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          (if m.1 + 1 < 2 ^ K then
            Set.Ioi (InformationTheory.pamBinaryPoint K m + InformationTheory.pamScale K)
          else ∅) =
        q - (if m = ⟨2 ^ K - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ then q else 0) := by
      intro m
      have hm : m.1 < 2 ^ K := m.2
      simp only [Fin.ext_iff]
      split_ifs with hlt hlast hlast
      · omega
      · rw [sub_zero]
        exact gaussianReal_real_Ioi_add hv _ _
      · rw [measureReal_empty, sub_self]
      · omega
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    push_cast
    rw [inv_pow]
    field_simp
  calc
    (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = 1}) / 2 ^ K
      ≤ (∑ m : Fin (2 ^ K),
          (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
            {y | 1 ≤ pamIndexDiff K m y}) / 2 ^ K :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hsub m) (by positivity)
    _ = (1 - (2 : ℝ)⁻¹ ^ K) *
          ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := hsum1

/-- For any `K ≥ 1` and `0 < v`, the average probability of `pamIndexDiff K m y = -1` is at most
`(1 - 2⁻¹ ^ K) * gaussianQ (pamScale K / √v)`. -/
theorem pamIndexDiff_avg_neg_one_le {K : ℕ} (hK : 1 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = -1}) / 2 ^ K ≤
      (1 - (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
  have hsub : ∀ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | pamIndexDiff K m y = -1} ≤
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | pamIndexDiff K m y ≤ -1} :=
    fun m ↦ measureReal_mono (fun y hy ↦ by simp only [Set.mem_ofPred_eq] at hy ⊢; omega)
      (measure_ne_top _ _)
  have hsum1 :
      (∑ m : Fin (2 ^ K),
          (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
            {y | pamIndexDiff K m y ≤ -1}) / 2 ^ K =
        (1 - (2 : ℝ)⁻¹ ^ K) *
          ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := by
    simp_rw [set_pamIndexDiff_le_neg_one hK]
    set q := ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ))
    have hterm : ∀ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          (if 0 < m.1 then
            Set.Iic (InformationTheory.pamBinaryPoint K m - InformationTheory.pamScale K)
          else ∅) =
        q - (if m = ⟨0, by positivity⟩ then q else 0) := by
      intro m
      simp only [Fin.ext_iff]
      split_ifs with hpos h0 h0
      · omega
      · rw [sub_zero]
        exact gaussianReal_real_Iic_sub hv _ _
      · rw [measureReal_empty, sub_self]
      · omega
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    push_cast
    rw [inv_pow]
    field_simp
  calc
    (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | pamIndexDiff K m y = -1}) / 2 ^ K
      ≤ (∑ m : Fin (2 ^ K),
          (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
            {y | pamIndexDiff K m y ≤ -1}) / 2 ^ K :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hsub m) (by positivity)
    _ = (1 - (2 : ℝ)⁻¹ ^ K) *
          ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v : ℝ)) := hsum1

/-- Average probability across all `2 ^ K` PAM messages that a noisy estimate
`y ~ gaussianReal (pamBinaryPoint K m) v` incurs a multi-step PAM index error
`2 ≤ |pamIndexDiff K m y|`. -/
noncomputable def pamIndexDiffGeTwoProb (K : ℕ) (v : ℝ≥0) : ℝ :=
  (∑ m : Fin (2 ^ K),
    (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
      {y | 2 ≤ |pamIndexDiff K m y|}) / 2 ^ K

/-- Definitional unfolding of `pamIndexDiffGeTwoProb`. -/
theorem pamIndexDiffGeTwoProb_def (K : ℕ) (v : ℝ≥0) :
    pamIndexDiffGeTwoProb K v =
      (∑ m : Fin (2 ^ K),
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
          {y | 2 ≤ |pamIndexDiff K m y|}) / 2 ^ K := rfl

private lemma card_filter_two_le_val {M : ℕ} (hM : 4 ≤ M) :
    (Finset.univ.filter (fun m : Fin M ↦ 2 ≤ m.1)).card = M - 2 := by
  have hcomp :
      Finset.univ.filter (fun m : Fin M ↦ ¬ (2 ≤ m.1)) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin M)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hcard_neg : (Finset.univ.filter (fun m : Fin M ↦ ¬ (2 ≤ m.1))).card = 2 := by
    rw [hcomp, Finset.card_pair hne]
  have huniv : (Finset.univ : Finset (Fin M)) =
      Finset.univ.filter (fun m : Fin M ↦ 2 ≤ m.1) ∪
        Finset.univ.filter (fun m : Fin M ↦ ¬ (2 ≤ m.1)) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj :
      Disjoint (Finset.univ.filter (fun m : Fin M ↦ 2 ≤ m.1))
        (Finset.univ.filter (fun m : Fin M ↦ ¬ (2 ≤ m.1))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hsum : (Finset.univ : Finset (Fin M)).card =
      (Finset.univ.filter (fun m : Fin M ↦ 2 ≤ m.1)).card +
        (Finset.univ.filter (fun m : Fin M ↦ ¬ (2 ≤ m.1))).card := by
    conv_lhs => rw [huniv]
    exact Finset.card_union_of_disjoint hdisj
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma card_filter_val_add_two_lt {M : ℕ} (hM : 4 ≤ M) :
    (Finset.univ.filter (fun m : Fin M ↦ m.1 + 2 < M)).card = M - 2 := by
  have hcomp :
      Finset.univ.filter (fun m : Fin M ↦ ¬ (m.1 + 2 < M)) =
        ({⟨M - 2, by omega⟩, ⟨M - 1, by omega⟩} : Finset (Fin M)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨M - 2, by omega⟩ : Fin M) ≠ ⟨M - 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  have hcard_neg : (Finset.univ.filter (fun m : Fin M ↦ ¬ (m.1 + 2 < M))).card = 2 := by
    rw [hcomp, Finset.card_pair hne]
  have huniv : (Finset.univ : Finset (Fin M)) =
      Finset.univ.filter (fun m : Fin M ↦ m.1 + 2 < M) ∪
        Finset.univ.filter (fun m : Fin M ↦ ¬ (m.1 + 2 < M)) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj :
      Disjoint (Finset.univ.filter (fun m : Fin M ↦ m.1 + 2 < M))
        (Finset.univ.filter (fun m : Fin M ↦ ¬ (m.1 + 2 < M))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hsum : (Finset.univ : Finset (Fin M)).card =
      (Finset.univ.filter (fun m : Fin M ↦ m.1 + 2 < M)).card +
        (Finset.univ.filter (fun m : Fin M ↦ ¬ (m.1 + 2 < M))).card := by
    conv_lhs => rw [huniv]
    exact Finset.card_union_of_disjoint hdisj
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Exact multi-step index-difference tail probability for `K ≥ 2` (`2 ^ K ≥ 4`) and `0 < v`:
$$\mathrm{pamIndexDiffGeTwoProb}(K, v)
  = 2(1 - 2 \cdot 2^{-K})\, Q\!\left(\frac{3 \eta_K}{\sqrt{v}}\right).$$ -/
theorem pamIndexDiffGeTwoProb_eq {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    pamIndexDiffGeTwoProb K v =
      2 * (1 - 2 * (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ (3 * InformationTheory.pamScale K / √(v : ℝ)) := by
  rw [pamIndexDiffGeTwoProb_def]
  set q₃ : ℝ := ProbabilityTheory.gaussianQ (3 * InformationTheory.pamScale K / √(v : ℝ))
  have hM4 : 4 ≤ 2 ^ K := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hterm : ∀ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v).real
        {y | 2 ≤ |pamIndexDiff K m y|} =
        (if 2 ≤ m.1 then q₃ else 0) + (if m.1 + 2 < 2 ^ K then q₃ else 0) := by
    intro m
    have hunion : {y : ℝ | 2 ≤ |pamIndexDiff K m y|} =
        {y : ℝ | pamIndexDiff K m y ≤ -2} ∪ {y : ℝ | 2 ≤ pamIndexDiff K m y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
      omega
    have hdisj : Disjoint {y : ℝ | pamIndexDiff K m y ≤ -2} {y : ℝ | 2 ≤ pamIndexDiff K m y} :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_ofPred_eq] at hy1 hy2
        omega
    rw [hunion, measureReal_union hdisj (measurableSet_two_le_pamIndexDiff hK m),
      set_pamIndexDiff_le_neg_two hK m, set_two_le_pamIndexDiff hK m]
    congr 1
    · split_ifs
      · exact gaussianReal_real_Iic_sub hv _ _
      · exact measureReal_empty
    · split_ifs
      · exact gaussianReal_real_Ioi_add hv _ _
      · exact measureReal_empty
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, card_filter_two_le_val hM4,
    card_filter_val_add_two_lt hM4]
  have h2le : (2 : ℕ) ≤ 2 ^ K := by omega
  rw [Nat.cast_sub h2le]
  have h2K_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
  push_cast
  rw [inv_pow]
  field_simp
  ring

/-- Multi-step PAM index errors `|mHat - m| ≥ 2` have `9x` larger squared distance exponent
than single-step PAM errors. -/
theorem pamIndexDiffGeTwo_sq_exponent (K : ℕ) (v : ℝ≥0) :
    (3 * InformationTheory.pamScale K / √(v : ℝ)) ^ 2 =
      9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2 := by
  ring

/-- Exponential Chernoff upper bound on `pamIndexDiffGeTwoProb K v` for `K ≥ 2` and `0 < v`,
exhibiting the `9x` larger quadratic exponent. -/
theorem pamIndexDiffGeTwoProb_le {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    pamIndexDiffGeTwoProb K v ≤
      (1 - 2 * (2 : ℝ)⁻¹ ^ K) *
        Real.exp (-9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2 / 2) := by
  rw [pamIndexDiffGeTwoProb_eq hK hv]
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd : 0 < InformationTheory.pamScale K := InformationTheory.pamSpacing_pos hM
  have harg : 0 ≤ 3 * InformationTheory.pamScale K / √(v : ℝ) := by positivity
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two harg
  rw [pamIndexDiffGeTwo_sq_exponent] at hq
  have hpow : 2 * (2 : ℝ)⁻¹ ^ K ≤ 1 / 2 := by
    have hp : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hK
    linarith
  have hcoeff : 0 ≤ 2 * (1 - 2 * (2 : ℝ)⁻¹ ^ K) := by linarith
  have hexp_eq :
      Real.exp (-(9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2) / 2) =
        Real.exp (-9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2 / 2) := by
    congr 1
    ring
  calc
    2 * (1 - 2 * (2 : ℝ)⁻¹ ^ K) *
        ProbabilityTheory.gaussianQ (3 * InformationTheory.pamScale K / √(v : ℝ))
      ≤ 2 * (1 - 2 * (2 : ℝ)⁻¹ ^ K) *
          ((1 / 2) * Real.exp (-(9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hq hcoeff
    _ = (1 - 2 * (2 : ℝ)⁻¹ ^ K) *
          Real.exp (-9 * (InformationTheory.pamScale K / √(v : ℝ)) ^ 2 / 2) := by
        rw [hexp_eq]
        ring

end Papers.arxiv_2403_10751

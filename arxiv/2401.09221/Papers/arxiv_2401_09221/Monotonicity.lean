module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch,
   Maor Meir Hajaj, "Multiple Subset Problem as an encryption scheme for communication",
   arXiv:2401.09221, https://arxiv.org/abs/2401.09221. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Finset.Interval
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2401_09221.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Probabilistic Monotonicity of MISSP Solvability

This module formalizes the two probabilistic monotonicity properties of MISSP stated in §2 of
Zadok, Voloch, Voloch-Bloch, and Hajaj (*"Multiple Subset Problem as an encryption scheme for
communication"*, `arXiv:2401.09221`):

1. **Antitonicity in the number of sets `n`**: for any entry distribution `μ : PMF ℕ` and fixed
   set size `m`, the probability that `n` i.i.d. random sets of size `m` admit at least one common
   nonempty subset sum is non-increasing in `n ≥ 1` (`misspExistenceProb_antitone_sets`).
2. **Monotonicity in the number of items `m`**: for any entry distribution `μ : PMF ℕ` and fixed
   number of sets `n`, the probability that `n` i.i.d. random sets of size `m` admit at least one
   common nonempty subset sum is non-decreasing in `m` (`misspExistenceProb_monotone_items`).
3. **Strict separation on non-degenerate `d`-digit distributions**: on the uniform distribution
   over `d`-digit base-`b` integers (`uniformDigitPMF`), going from `n = 1` to `n = 2` sets
   strictly decreases the solvability probability (`misspExistenceProb_uniformDigit_strict_sets`).

## Main definitions

- `Papers.arxiv_2401_09221.iidListPMF`: distribution of `k` i.i.d. draws from a `PMF`.
- `Papers.arxiv_2401_09221.iidGridPMF`: distribution of an `n × m` i.i.d. random grid.
- `Papers.arxiv_2401_09221.misspExistenceProb`: probability that an `n × m` i.i.d. random grid
  belongs to `MISSP`.
- `Papers.arxiv_2401_09221.digitRange`, `Papers.arxiv_2401_09221.uniformDigitPMF`: uniform
  distribution on `d`-digit base-`b` integers `[b^(d-1), b^d)`.

## Main results

- `Papers.arxiv_2401_09221.misspExistenceProb_antitone_sets`: decreasing in `n ≥ 1`.
- `Papers.arxiv_2401_09221.misspExistenceProb_monotone_items`: increasing in `m`.
- `Papers.arxiv_2401_09221.misspExistenceProb_one_set`: solvability probability is `1` when
  `n = 1` and `m ≥ 1`.
- `Papers.arxiv_2401_09221.misspExistenceProb_two_sets_one_item_lt_one`,
  `Papers.arxiv_2401_09221.misspExistenceProb_uniformDigit_strict_sets`: strict decrease for
  non-degenerate distributions including uniform `d`-digit integers.
-/

public section

namespace Papers.arxiv_2401_09221

open scoped ENNReal

/-! ### Independent Random Grids and Solvability Probability -/

/-- The distribution of a list of `k` i.i.d. draws from `μ`. -/
noncomputable def iidListPMF {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | k + 1 => μ.bind fun a ↦ (iidListPMF μ k).map (a :: ·)

/-- The distribution of an `n × m` family of sets whose entries are i.i.d. draws from `μ`. -/
noncomputable def iidGridPMF (μ : PMF ℕ) (n m : ℕ) : PMF (List (List ℕ)) :=
  iidListPMF (iidListPMF μ m) n

/-- The probability that `n` i.i.d. random sets of `m` elements drawn from `μ` admit at least one
common nonempty subset sum (`arXiv:2401.09221`, §2). -/
noncomputable def misspExistenceProb (μ : PMF ℕ) (n m : ℕ) : ℝ≥0∞ :=
  (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP}

/-- The finite set of all `d`-digit integers in base `b`: `{x | b ^ (d - 1) ≤ x < b ^ d}`. -/
def digitRange (b d : ℕ) : Finset ℕ :=
  Finset.Ico (b ^ (d - 1)) (b ^ d)

/-- `digitRange b d` is nonempty whenever `2 ≤ b` and `1 ≤ d`. -/
theorem digitRange_nonempty {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) :
    (digitRange b d).Nonempty := by
  refine ⟨b ^ (d - 1), Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
  have hlt : d - 1 < d := by omega
  exact Nat.pow_lt_pow_right (by omega) hlt

/-- The uniform probability mass function on `d`-digit base-`b` integers. -/
noncomputable def uniformDigitPMF (b d : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d) : PMF ℕ :=
  Cslib.Probability.PMF.uniformOfFinset (digitRange b d) (digitRange_nonempty hb hd)

/-! ### Structural Lemmas for `iidListPMF` and `iidGridPMF` -/

private theorem length_eq_of_mem_support_iidListPMF {α : Type*} {μ : PMF α} {k : ℕ}
    {l : List α} (hl : l ∈ (iidListPMF μ k).support) : l.length = k := by
  induction k generalizing l with
  | zero =>
    simp only [iidListPMF, PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    rfl
  | succ k ih =>
    simp only [iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hl
    rcases hl with ⟨a, -, rest, hrest, rfl⟩
    simp [ih hrest]

private theorem iidGridPMF_succ_items (μ : PMF ℕ) (n m : ℕ) :
    iidGridPMF μ n (m + 1) =
      (iidListPMF μ n).bind fun col ↦
        (iidGridPMF μ n m).map fun G ↦ List.zipWith List.cons col G := by
  induction n with
  | zero =>
    simp [iidGridPMF, iidListPMF]
  | succ n ih =>
    calc
      iidGridPMF μ (n + 1) (m + 1)
          = (iidListPMF μ (m + 1)).bind fun row ↦ (iidGridPMF μ n (m + 1)).map (row :: ·) := rfl
      _ = (μ.bind fun a ↦ (iidListPMF μ m).map (a :: ·)).bind fun row ↦
            (iidGridPMF μ n (m + 1)).map (row :: ·) := rfl
      _ = μ.bind fun a ↦ (iidListPMF μ m).bind fun r ↦
            (iidGridPMF μ n (m + 1)).map ((a :: r) :: ·) := by
            rw [PMF.bind_bind]
            congr 1; funext a
            rw [PMF.bind_map]
            rfl
      _ = μ.bind fun a ↦ (iidListPMF μ m).bind fun r ↦
            (iidListPMF μ n).bind fun cs ↦
              (iidGridPMF μ n m).map fun G ↦ (a :: r) :: List.zipWith List.cons cs G := by
            congr 1; funext a; congr 1; funext r
            rw [ih, PMF.map_bind]
            congr 1; funext cs
            rw [PMF.map_comp]
            rfl
      _ = μ.bind fun a ↦ (iidListPMF μ n).bind fun cs ↦
            (iidListPMF μ m).bind fun r ↦
              (iidGridPMF μ n m).map fun G ↦ (a :: r) :: List.zipWith List.cons cs G := by
            congr 1; funext a
            exact PMF.bind_comm (iidListPMF μ m) (iidListPMF μ n) _
      _ = (iidListPMF μ (n + 1)).bind fun col ↦
            (iidGridPMF μ (n + 1) m).map fun G ↦ List.zipWith List.cons col G := by
            simp only [iidGridPMF, iidListPMF]
            rw [PMF.bind_bind]
            congr 1; funext a
            rw [PMF.bind_map]
            congr 1; funext cs
            simp only [Function.comp_apply, PMF.map_bind]
            congr 1; funext r
            rw [PMF.map_comp]
            rfl

/-! ### Monotonicity in `n` (Number of Sets) and `m` (Number of Items) (§2) -/

private theorem misspExistenceProb_succ_sets_le (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    misspExistenceProb μ (n + 1) m ≤ misspExistenceProb μ n m := by
  unfold misspExistenceProb
  change ((iidListPMF μ m).bind fun row ↦ (iidGridPMF μ n m).map (row :: ·)).toOuterMeasure
    {G | ⟨G⟩ ∈ MISSP} ≤ (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP}
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun row ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine (iidGridPMF μ n m).toOuterMeasure_mono fun G ⟨hmem, hG⟩ ↦ ?_
  have hGne : G ≠ [] := by
    have hlen := length_eq_of_mem_support_iidListPMF hG
    intro hnil
    subst hnil
    simp at hlen
    omega
  obtain ⟨s, hs⟩ := mem_MISSP_iff.mp hmem
  exact mem_MISSP_iff.mpr ⟨s, isCommonSubsetSum_of_cons hGne hs⟩

/-- **Antitonicity in the number of sets** (`arXiv:2401.09221`, §2): as the number of sets `n`
increases (`1 ≤ n₁ ≤ n₂`), the probability of obtaining at least one common subset sum does not
increase. -/
theorem misspExistenceProb_antitone_sets (μ : PMF ℕ) (m : ℕ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    misspExistenceProb μ n₂ m ≤ misspExistenceProb μ n₁ m := by
  induction hle with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact (misspExistenceProb_succ_sets_le μ (le_trans hn₁ hk) m).trans ih

private theorem misspExistenceProb_le_succ_items (μ : PMF ℕ) (n m : ℕ) :
    misspExistenceProb μ n m ≤ misspExistenceProb μ n (m + 1) := by
  unfold misspExistenceProb
  rw [iidGridPMF_succ_items, PMF.toOuterMeasure_bind_apply]
  have hrow : ∀ col ∈ (iidListPMF μ n).support,
      (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP} ≤
        ((iidGridPMF μ n m).map fun G ↦ List.zipWith List.cons col G).toOuterMeasure
          {G | ⟨G⟩ ∈ MISSP} := by
    intro col hcol
    have hcol_len : col.length = n := length_eq_of_mem_support_iidListPMF hcol
    rw [PMF.toOuterMeasure_map_apply]
    refine (iidGridPMF μ n m).toOuterMeasure_mono fun G ⟨hmem, hG⟩ ↦ ?_
    have hG_len : G.length = n := length_eq_of_mem_support_iidListPMF hG
    obtain ⟨s, hs⟩ := mem_MISSP_iff.mp hmem
    exact mem_MISSP_iff.mpr ⟨s, isCommonSubsetSum_zipWith_cons (hcol_len.trans hG_len.symm) hs⟩
  calc
    (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP}
        = (∑' col, iidListPMF μ n col) *
            (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP} := by
          rw [PMF.tsum_coe, one_mul]
    _ = ∑' col, iidListPMF μ n col *
          (iidGridPMF μ n m).toOuterMeasure {G | ⟨G⟩ ∈ MISSP} := by
          rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' col, iidListPMF μ n col *
          ((iidGridPMF μ n m).map fun G ↦ List.zipWith List.cons col G).toOuterMeasure
            {G | ⟨G⟩ ∈ MISSP} := by
          refine tsum_le_tsum fun col ↦ ?_
          by_cases hcol : col ∈ (iidListPMF μ n).support
          · exact mul_le_mul_of_nonneg_left (hrow col hcol) zero_le
          · have h0 : iidListPMF μ n col = 0 := (PMF.apply_eq_zero_iff _ _).mpr hcol
            simp [h0]

/-- **Monotonicity in the number of items per set** (`arXiv:2401.09221`, §2): as the number of
items `m` in each set increases (`m₁ ≤ m₂`), the probability of obtaining at least one common
subset sum does not decrease. -/
theorem misspExistenceProb_monotone_items (μ : PMF ℕ) (n : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    misspExistenceProb μ n m₁ ≤ misspExistenceProb μ n m₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact ih.trans (misspExistenceProb_le_succ_items μ n k)

/-! ### Exact Boundary Values and Strict Monotonicity on Non-Degenerate Distributions -/

/-- With zero sets (`n = 0`), the empty family does not belong to `MISSP`, so the solvability
probability is `0`. -/
theorem misspExistenceProb_zero_sets (μ : PMF ℕ) (m : ℕ) :
    misspExistenceProb μ 0 m = 0 := by
  unfold misspExistenceProb
  simp only [iidGridPMF, iidListPMF, PMF.toOuterMeasure_pure_apply]
  have hnot : ([] : List (List ℕ)) ∉ ({G | ⟨G⟩ ∈ MISSP} : Set (List (List ℕ))) := by
    simp only [Set.mem_ofPred_eq, mem_MISSP_iff, isCommonSubsetSum_iff]
    rintro ⟨-, hne, -⟩
    exact hne rfl
  simp [hnot]

/-- With a single nonempty set (`n = 1`, `m ≥ 1`), a common nonempty subset sum always exists, so
the solvability probability equals `1`. -/
theorem misspExistenceProb_one_set (μ : PMF ℕ) {m : ℕ} (hm : 1 ≤ m) :
    misspExistenceProb μ 1 m = 1 := by
  unfold misspExistenceProb
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro G hG
  simp only [iidGridPMF, iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hG
  rcases hG with ⟨row, hrow, -, rfl, rfl⟩
  have hrow_len : row.length = m := length_eq_of_mem_support_iidListPMF hrow
  cases row with
  | nil => simp at hrow_len; omega
  | cons a rest =>
    exact mem_MISSP_iff.mpr
      ⟨a, isCommonSubsetSum_singleton_iff.mpr (isNonemptySubsetSum_of_mem (by simp))⟩

/-- Whenever `μ` assigns positive probability to at least two distinct integers, two random
singleton sets fail to share a common subset sum with positive probability, so
`misspExistenceProb μ 2 1 < 1`. -/
theorem misspExistenceProb_two_sets_one_item_lt_one {μ : PMF ℕ} {a b : ℕ}
    (ha : a ∈ μ.support) (hb : b ∈ μ.support) (hab : a ≠ b) :
    misspExistenceProb μ 2 1 < 1 := by
  have hsup : ([[a], [b]] : List (List ℕ)) ∈ (iidGridPMF μ 2 1).support := by
    simp only [iidGridPMF, iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      PMF.support_pure, Set.mem_singleton_iff]
    refine ⟨[a], ?_, [[b]], ?_, rfl⟩
    · exact ⟨a, ha, [], rfl, rfl⟩
    · exact ⟨[b], ⟨b, hb, [], rfl, rfl⟩, [], rfl, rfl⟩
  have hnot : ([[a], [b]] : List (List ℕ)) ∉ ({G | ⟨G⟩ ∈ MISSP} : Set (List (List ℕ))) := by
    simp only [Set.mem_ofPred_eq, mem_MISSP_iff, isCommonSubsetSum_iff]
    rintro ⟨s, -, hall⟩
    have hsa : s = a := isNonemptySubsetSum_singleton_iff.mp (hall [a] (by simp))
    have hsb : s = b := isNonemptySubsetSum_singleton_iff.mp (hall [b] (by simp))
    exact hab (hsa.symm.trans hsb)
  have hne1 : misspExistenceProb μ 2 1 ≠ 1 := by
    unfold misspExistenceProb
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_one_iff]
    intro hsub
    exact hnot (hsub hsup)
  exact lt_of_le_of_ne (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) hne1

/-- On the uniform distribution over `d`-digit base-`b` integers (`b ≥ 2`, `d ≥ 1`, excluding the
degenerate 1-element case `b = 2, d = 1` where only `1` is a 1-digit binary integer), increasing
from `1` set to `2` sets strictly reduces the solvability probability. -/
theorem misspExistenceProb_uniformDigit_strict_sets {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hcard : 2 ≤ b ^ d - b ^ (d - 1)) :
    misspExistenceProb (uniformDigitPMF b d hb hd) 2 1 <
      misspExistenceProb (uniformDigitPMF b d hb hd) 1 1 := by
  rw [misspExistenceProb_one_set _ le_rfl]
  have ha : b ^ (d - 1) ∈ (uniformDigitPMF b d hb hd).support := by
    rw [uniformDigitPMF, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
    exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hb' : b ^ (d - 1) + 1 ∈ (uniformDigitPMF b d hb hd).support := by
    rw [uniformDigitPMF, Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact misspExistenceProb_two_sets_one_item_lt_one ha hb' (by omega)

end Papers.arxiv_2401_09221

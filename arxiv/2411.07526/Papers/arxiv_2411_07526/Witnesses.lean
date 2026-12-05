module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randolph T. Bushman, Tanya M. Tebcherani,
   Alhassan S. Yasin, "QR Sort: A Novel Non-Comparative Sorting Algorithm", arXiv:2411.07526,
   https://arxiv.org/abs/2411.07526. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07526.Complexity

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses for QR Sort (`arXiv:2411.07526`)

Concrete, unconditional, non-degenerate witnesses verifying joint hypothesis satisfiability across
all main definitions, theorems, algorithms, and optimizations in `Papers.arxiv_2411_07526`:

* `sampleSeq`: length-8 sequence with negative values and repeated entries (`-10`, `25`), exercising
  the full two-pass branch of Algorithm 2 at `d = ⌊√84⌋ = 9`.
* `fig1Seq`: length-8 sequence with `min = 0`, `max = 73`, `m = 74`, `d = ⌊√74⌋ = 8 = 2^3`,
  matching the parameters of Figure 1 (`main.tex:113`) and Section 3.5 bitwise key substitution.
* `bypassSeq`: length-6 sequence with `m = 6 = n` and `d = m + 1 = 7`, exercising Corollary 1
  and the single-pass bypass branch of Algorithm 2.
* `shiftedSeq`: length-4 sequence with `min = 100`, illustrating Section 3.4 quotient-bin savings.
-/

public section

namespace Papers.arxiv_2411_07526

/-- Concrete length-8 integer sequence with negative values and duplicate entries (`-10`, `25`). -/
def sampleSeq : Fin 8 → ℤ :=
  ![-10, 25, -10, 3, 25, 0, -3, 73]

/-- Expected sorted output for `sampleSeq`. -/
def sampleSeqSorted : Fin 8 → ℤ :=
  ![-10, -10, -3, 0, 3, 25, 25, 73]

/-- Concrete length-8 sequence matching Figure 1 (`main.tex:113`) with `min = 0`, `max = 73`,
`m = 74`, and `d = ⌊√74⌋ = 8 = 2^3`. -/
def fig1Seq : Fin 8 → ℤ :=
  ![73, 0, 16, 8, 73, 1, 24, 8]

/-- Expected sorted output for `fig1Seq`. -/
def fig1SeqSorted : Fin 8 → ℤ :=
  ![0, 1, 8, 8, 16, 24, 73, 73]

/-- Concrete length-6 sequence with `m = 6 = n` and `d = m + 1 = 7` for Corollary 1. -/
def bypassSeq : Fin 6 → ℤ :=
  ![4, 1, 5, 1, 3, 0]

/-- Expected sorted output for `bypassSeq`. -/
def bypassSeqSorted : Fin 6 → ℤ :=
  ![0, 1, 1, 3, 4, 5]

/-- Concrete shifted positive sequence with `min = 100`, `max = 107`, `m = 8` for Section 3.4. -/
def shiftedSeq : Fin 4 → ℤ :=
  ![105, 100, 107, 102]

/-- Helper certifying `minVal` from an explicit lower bound and witness index. -/
private theorem minVal_eq_of_bounds {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (v : ℤ)
    (hle : ∀ i : Fin n, v ≤ S i) (i₀ : Fin n) (heq : S i₀ = v) :
    minVal S hn = v :=
  le_antisymm (heq ▸ minVal_le S hn i₀) (by
    obtain ⟨i, hi⟩ := exists_eq_minVal S hn
    exact hi ▸ hle i)

/-- Helper certifying `maxVal` from an explicit upper bound and witness index. -/
private theorem maxVal_eq_of_bounds {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (v : ℤ)
    (hle : ∀ i : Fin n, S i ≤ v) (i₀ : Fin n) (heq : S i₀ = v) :
    maxVal S hn = v :=
  le_antisymm (by
    obtain ⟨i, hi⟩ := exists_eq_maxVal S hn
    exact hi ▸ hle i) (heq ▸ le_maxVal S hn i₀)

/-- Helper certifying `A ∘ Tuple.sort A = expected` whenever `expected` is monotone and agrees as
a list permutation with `A`. -/
private theorem comp_tupleSort_eq_of_perm_monotone {n : ℕ} (A expected : Fin n → ℤ)
    (hmono : Monotone expected) (hperm : (List.ofFn expected).Perm (List.ofFn A)) :
    A ∘ Tuple.sort A = expected := by
  have h1 : (List.ofFn (A ∘ Tuple.sort A)).Perm (List.ofFn expected) :=
    (Equiv.Perm.ofFn_comp_perm (Tuple.sort A) A).trans hperm.symm
  have hlist : List.ofFn (A ∘ Tuple.sort A) = List.ofFn expected :=
    h1.eq_of_pairwise' (Tuple.monotone_sort A).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact List.ofFn_injective hlist

/-- Helper certifying `Nat.sqrt m = q` from `q * q ≤ m < (q + 1) * (q + 1)`. -/
private theorem natSqrt_eq_of_bounds {m q : ℕ} (hlo : q * q ≤ m) (hhi : m < (q + 1) * (q + 1)) :
    Nat.sqrt m = q := by
  have h1 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have h2 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : Nat.sqrt m + 1 ≤ q := hlt
    have : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ q * q := Nat.mul_le_mul this this
    omega
  · have : q + 1 ≤ Nat.sqrt m := hgt
    have : (q + 1) * (q + 1) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul this this
    omega

/-- Non-degenerate joint witness for Theorems 1–2, Algorithm 2 (two-pass branch), and
Proposition 1 on `sampleSeq` (`n = 8`, `m = 84`, `d = ⌊√84⌋ = 9`, negative entries and
duplicates `-10` and `25`). -/
theorem nonvacuity_qrSort_signed_duplicates :
    minVal sampleSeq (Nat.zero_lt_succ 7) = -10 ∧
    maxVal sampleSeq (Nat.zero_lt_succ 7) = 73 ∧
    rangePlusOne sampleSeq (Nat.zero_lt_succ 7) = 84 ∧
    Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7)) = 9 ∧
    IsStableKeySort sampleSeq
      (qrSortDest (fun _ K => countingSortDest K) sampleSeq (Nat.zero_lt_succ 7)
        (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7)))) ∧
    qrSortDest (fun _ K => countingSortDest K) sampleSeq (Nat.zero_lt_succ 7)
      (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7))) 0 <
      qrSortDest (fun _ K => countingSortDest K) sampleSeq (Nat.zero_lt_succ 7)
        (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7))) 2 ∧
    qrSortDest (fun _ K => countingSortDest K) sampleSeq (Nat.zero_lt_succ 7)
      (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7))) 1 <
      qrSortDest (fun _ K => countingSortDest K) sampleSeq (Nat.zero_lt_succ 7)
        (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7))) 4 ∧
    (qrSortM sampleSeq (Nat.zero_lt_succ 7)
      (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7)))
      (Nat.sqrt_pos.mpr (rangePlusOne_pos sampleSeq (Nat.zero_lt_succ 7)))).ret =
      sampleSeqSorted ∧
    (qrSortM sampleSeq (Nat.zero_lt_succ 7)
      (Nat.sqrt (rangePlusOne sampleSeq (Nat.zero_lt_succ 7)))
      (Nat.sqrt_pos.mpr (rangePlusOne_pos sampleSeq (Nat.zero_lt_succ 7)))).time = 75 := by
  have hn : 0 < 8 := Nat.zero_lt_succ 7
  have hmin : minVal sampleSeq hn = -10 :=
    minVal_eq_of_bounds sampleSeq hn (-10) (by decide) 0 rfl
  have hmax : maxVal sampleSeq hn = 73 :=
    maxVal_eq_of_bounds sampleSeq hn 73 (by decide) 7 rfl
  have hrange : rangePlusOne sampleSeq hn = 84 := by
    have hcoe := coe_rangePlusOne sampleSeq hn
    rw [hmin, hmax] at hcoe
    omega
  have hd_eq : Nat.sqrt (rangePlusOne sampleSeq hn) = 9 := by
    rw [hrange]
    exact natSqrt_eq_of_bounds (by decide) (by decide)
  have hd : 0 < Nat.sqrt (rangePlusOne sampleSeq hn) :=
    Nat.sqrt_pos.mpr (rangePlusOne_pos sampleSeq hn)
  have hstab : IsStableKeySort sampleSeq
      (qrSortDest (fun _ K => countingSortDest K) sampleSeq hn
        (Nat.sqrt (rangePlusOne sampleSeq hn))) :=
    qrSort_isStableKeySort (fun _ K => countingSortDest K)
      (fun _ K => isStableKeySort_countingSortDest K) sampleSeq hn hd
  have hret : (qrSortM sampleSeq hn (Nat.sqrt (rangePlusOne sampleSeq hn)) hd).ret =
      sampleSeqSorted := by
    rw [qrSortM_ret_eq_comp_tupleSort]
    apply comp_tupleSort_eq_of_perm_monotone
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [sampleSeqSorted]
    · decide
  have htime : (qrSortM sampleSeq hn (Nat.sqrt (rangePlusOne sampleSeq hn)) hd).time = 75 := by
    have hnz : (rangePlusOne sampleSeq hn - 1) / Nat.sqrt (rangePlusOne sampleSeq hn) ≠ 0 := by
      rw [hd_eq, hrange]
      decide
    rw [qrSortM_time_of_twoPass sampleSeq hn hd hnz, hd_eq, hrange]
  refine ⟨hmin, hmax, hrange, hd_eq, hstab, ?_, ?_, hret, htime⟩
  · exact hstab.stable 0 2 (by decide) rfl
  · exact hstab.stable 1 4 (by decide) rfl

/-- Non-degenerate witness matching Figure 1 (`main.tex:113`, `n = 8`, `m = 74`, `d = ⌊√74⌋ = 8`)
and Section 3.5 bitwise key substitution (`d = 2^3`). -/
theorem nonvacuity_figure1_bitwise :
    minVal fig1Seq (Nat.zero_lt_succ 7) = 0 ∧
    maxVal fig1Seq (Nat.zero_lt_succ 7) = 73 ∧
    rangePlusOne fig1Seq (Nat.zero_lt_succ 7) = 74 ∧
    Nat.sqrt (rangePlusOne fig1Seq (Nat.zero_lt_succ 7)) = 8 ∧
    bitwiseQRSortDest (fun _ K => countingSortDest K) fig1Seq (Nat.zero_lt_succ 7) 3 =
      qrSortDest (fun _ K => countingSortDest K) fig1Seq (Nat.zero_lt_succ 7)
        (Nat.sqrt (rangePlusOne fig1Seq (Nat.zero_lt_succ 7))) ∧
    (qrSortM fig1Seq (Nat.zero_lt_succ 7)
      (Nat.sqrt (rangePlusOne fig1Seq (Nat.zero_lt_succ 7)))
      (Nat.sqrt_pos.mpr (rangePlusOne_pos fig1Seq (Nat.zero_lt_succ 7)))).ret =
      fig1SeqSorted := by
  have hn : 0 < 8 := Nat.zero_lt_succ 7
  have hmin : minVal fig1Seq hn = 0 :=
    minVal_eq_of_bounds fig1Seq hn 0 (by decide) 1 rfl
  have hmax : maxVal fig1Seq hn = 73 :=
    maxVal_eq_of_bounds fig1Seq hn 73 (by decide) 0 rfl
  have hrange : rangePlusOne fig1Seq hn = 74 := by
    have hcoe := coe_rangePlusOne fig1Seq hn
    rw [hmin, hmax] at hcoe
    omega
  have hd_eq : Nat.sqrt (rangePlusOne fig1Seq hn) = 8 := by
    rw [hrange]
    exact natSqrt_eq_of_bounds (by decide) (by decide)
  have hd : 0 < Nat.sqrt (rangePlusOne fig1Seq hn) :=
    Nat.sqrt_pos.mpr (rangePlusOne_pos fig1Seq hn)
  have hbit : bitwiseQRSortDest (fun _ K => countingSortDest K) fig1Seq hn 3 =
      qrSortDest (fun _ K => countingSortDest K) fig1Seq hn
        (Nat.sqrt (rangePlusOne fig1Seq hn)) := by
    rw [bitwiseQRSortDest_eq_qrSortDest, hd_eq]
    rfl
  have hret : (qrSortM fig1Seq hn (Nat.sqrt (rangePlusOne fig1Seq hn)) hd).ret = fig1SeqSorted := by
    rw [qrSortM_ret_eq_comp_tupleSort]
    apply comp_tupleSort_eq_of_perm_monotone
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [fig1SeqSorted]
    · decide
  exact ⟨hmin, hmax, hrange, hd_eq, hbit, hret⟩

/-- Non-degenerate joint witness for Corollary 1 on
`bypassSeq` (`n = 6`, `m = 6 = 1 * n`, `d = m + 1 = 7`), verifying quotient-sort bypass, sorted
output, and exact linear time/space. -/
theorem nonvacuity_bypass_quotient_corollary :
    rangePlusOne bypassSeq (Nat.zero_lt_succ 5) = 6 ∧
    rangePlusOne bypassSeq (Nat.zero_lt_succ 5) /
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) = 0 ∧
    (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) - 1) /
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) = 0 ∧
    qrSortDest (fun _ K => countingSortDest K) bypassSeq (Nat.zero_lt_succ 5)
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) =
      countingSortDest
        (remainderKey bypassSeq (Nat.zero_lt_succ 5)
          (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1)) ∧
    (qrSortM bypassSeq (Nat.zero_lt_succ 5)
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) (Nat.succ_pos _)).ret =
      bypassSeqSorted ∧
    (qrSortM bypassSeq (Nat.zero_lt_succ 5)
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) (Nat.succ_pos _)).time = 36 ∧
    qrSortAuxSpace 6 (rangePlusOne bypassSeq (Nat.zero_lt_succ 5))
      (rangePlusOne bypassSeq (Nat.zero_lt_succ 5) + 1) = 19 := by
  have hn : 0 < 6 := Nat.zero_lt_succ 5
  have hmin : minVal bypassSeq hn = 0 :=
    minVal_eq_of_bounds bypassSeq hn 0 (by decide) 5 rfl
  have hmax : maxVal bypassSeq hn = 5 :=
    maxVal_eq_of_bounds bypassSeq hn 5 (by decide) 2 rfl
  have hrange : rangePlusOne bypassSeq hn = 6 := by
    have hcoe := coe_rangePlusOne bypassSeq hn
    rw [hmin, hmax] at hcoe
    omega
  have hm_le : (rangePlusOne bypassSeq hn : ℝ) ≤ 1 * (6 : ℝ) := by
    rw [hrange]
    norm_num
  have hcor := corollary_bypass_quotient_algorithm bypassSeq hn hm_le
  have hmaxq : (rangePlusOne bypassSeq hn - 1) / (rangePlusOne bypassSeq hn + 1) = 0 := hcor.2.1
  have hret : (qrSortM bypassSeq hn (rangePlusOne bypassSeq hn + 1) (Nat.succ_pos _)).ret =
      bypassSeqSorted := by
    rw [qrSortM_ret_eq_comp_tupleSort]
    apply comp_tupleSort_eq_of_perm_monotone
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [bypassSeqSorted]
    · decide
  have htime :
      (qrSortM bypassSeq hn (rangePlusOne bypassSeq hn + 1) (Nat.succ_pos _)).time = 36 := by
    rw [qrSortM_time_of_bypass bypassSeq hn (Nat.succ_pos _) hmaxq, hrange]
  have hspace :
      qrSortAuxSpace 6 (rangePlusOne bypassSeq hn) (rangePlusOne bypassSeq hn + 1) = 19 := by
    rw [qrSortAuxSpace_of_bypass hmaxq, hrange]
  exact ⟨hrange, hcor.1, hcor.2.1, hcor.2.2.1, hret, htime, hspace⟩

/-- Non-degenerate witness for Section 3.4 showing strict quotient-bin savings from subtracting
`min(S)` (`2 < 27` bins on `shiftedSeq` with `min = 100`, `max = 107`, `d = 4`). -/
theorem nonvacuity_subtraction_free_bin_savings :
    (rangePlusOne shiftedSeq (Nat.zero_lt_succ 3) - 1) / 4 + 1 = 2 ∧
    (maxVal shiftedSeq (Nat.zero_lt_succ 3)).toNat / 4 + 1 = 27 ∧
    (rangePlusOne shiftedSeq (Nat.zero_lt_succ 3) - 1) / 4 + 1 <
      (maxVal shiftedSeq (Nat.zero_lt_succ 3)).toNat / 4 + 1 := by
  have hn : 0 < 4 := Nat.zero_lt_succ 3
  have hmin : minVal shiftedSeq hn = 100 :=
    minVal_eq_of_bounds shiftedSeq hn 100 (by decide) 1 rfl
  have hmax : maxVal shiftedSeq hn = 107 :=
    maxVal_eq_of_bounds shiftedSeq hn 107 (by decide) 2 rfl
  have hrange : rangePlusOne shiftedSeq hn = 8 := by
    have hcoe := coe_rangePlusOne shiftedSeq hn
    rw [hmin, hmax] at hcoe
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrange]
  · rw [hmax]; decide
  · exact normalized_quotientBins_lt_raw shiftedSeq hn (by decide) (by rw [hmin]; decide)

end Papers.arxiv_2411_07526

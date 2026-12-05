module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2409_13395.BartholdiReduction
public import Papers.arxiv_2409_13395.ZeroSumSeries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integer D-Finiteness of Low-`t` and Consecutive-`t` Reduced Walk Series

This module formalizes Section 3.3(1) of Corentin Bodart, *A virtually nilpotent group whose
Green series is not D-finite* (`arXiv:2409.13395`), proving that all reduced closed walks over
`bodartMultiset = {x, x⁻¹} + 8 • {t}` with at most four `t`-letters, or six `t`-letters
including at least one consecutive `tt` pair, have integer D-finite generating series:

1. **Low-`t` reduced walk series (`m = 0, 2, 4`)**: expresses `reducedWalkSeries genX genT 8 m`
   for `m = 0, 2, 4` explicitly in terms of `zeroSumSeries 1`, `zeroSumSeries 2`, and
   `zeroSumSeries 3`, deducing `PowerSeries.IsIntDFinite`.
2. **Consecutive vs. non-consecutive six-`t` split**: partitions `reducedSkeletons genX genT 6 n`
   into `consecSixSkeletons n` (`∃ i : Fin 5, a i.succ.castSucc = 0`) and `nonConsecSixSkeletons n`
   (`∀ i : Fin 5, a i.succ.castSucc ≠ 0`), decomposes
   `reducedWalkSeries genX genT 8 6 = consecSixWalkSeries + nonConsecSixWalkSeries`, and proves
   `PowerSeries.IsIntDFinite consecSixWalkSeries`.

## Main declarations

* `Papers.arxiv_2409_13395.reducedWalkSeries_bodart_zero_eq`,
  `Papers.arxiv_2409_13395.isIntDFinite_reducedWalkSeries_zero`.
* `Papers.arxiv_2409_13395.reducedWalkSeries_bodart_two_eq`,
  `Papers.arxiv_2409_13395.isIntDFinite_reducedWalkSeries_two`.
* `Papers.arxiv_2409_13395.reducedWalkSeries_bodart_four_eq`,
  `Papers.arxiv_2409_13395.isIntDFinite_reducedWalkSeries_four`.
* `Papers.arxiv_2409_13395.consecSixSkeletons`,
  `Papers.arxiv_2409_13395.nonConsecSixSkeletons`,
  `Papers.arxiv_2409_13395.consecSixWalkSeries`,
  `Papers.arxiv_2409_13395.nonConsecSixWalkSeries`,
  `Papers.arxiv_2409_13395.reducedWalkSeries_bodart_six_eq_add`,
  `Papers.arxiv_2409_13395.isIntDFinite_consecSixWalkSeries`.

## Source correspondence

* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.3(1), lines 52–60 (D-finiteness of `R_1`, covering words with at most four `t`'s
    or six `t`'s with two consecutive `t`'s).
-/

@[expose] public section

open scoped Polynomial PowerSeries
open Finset.HasAntidiagonal

namespace Papers.arxiv_2409_13395

/-! ### 1. Reusable Finset Convolution Helper and Auxiliary Zero-Sum Subsets -/

section ConvolutionHelpers

private lemma card_convImage {α β γ : Type*} [DecidableEq γ]
    (A : ℕ → Finset α) (B : ℕ → Finset β) (f : α → β → γ)
    (hf : ∀ {a₁ a₂ b₁ b₂}, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (wA : α → ℕ) (wB : β → ℕ)
    (hwA : ∀ {k a}, a ∈ A k → wA a = k)
    (hwB : ∀ {k b}, b ∈ B k → wB b = k)
    (N : ℕ) :
    ((antidiagonal N).biUnion fun p ↦
      (A p.1 ×ˢ B p.2).image fun q ↦ f q.1 q.2).card =
    ∑ p ∈ antidiagonal N, (A p.1).card * (B p.2).card := by
  classical
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_image_of_injective, Finset.card_product]
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨rfl, rfl⟩ := hf h
    rfl
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg1 hg2
    rw [Finset.mem_image] at hg1 hg2
    rcases hg1 with ⟨⟨a₁, b₁⟩, hmem1, rfl⟩
    rcases hg2 with ⟨⟨a₂, b₂⟩, hmem2, heq⟩
    obtain ⟨rfl, rfl⟩ := hf heq
    rw [Finset.mem_product] at hmem1 hmem2
    have hp1 : wA a₂ = p.1 := hwA hmem1.1
    have hq1 : wA a₂ = q.1 := hwA hmem2.1
    have hp2 : wB b₂ = p.2 := hwB hmem1.2
    have hq2 : wB b₂ = q.2 := hwB hmem2.2
    exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))

/-- Zero-sum `2`-tuples of `ℓ¹`-norm `k` with nonzero first coordinate. -/
def nzZeroSumTuples2 (k : ℕ) : Finset (Fin 2 → ℤ) :=
  (zeroSumTuples 2 k).filter fun b ↦ b 0 ≠ 0

/-- Cardinality of `nzZeroSumTuples2 k`. -/
def nzZeroSumCount2 (k : ℕ) : ℕ :=
  (nzZeroSumTuples2 k).card

@[simp]
theorem mem_nzZeroSumTuples2 {k : ℕ} {b : Fin 2 → ℤ} :
    b ∈ nzZeroSumTuples2 k ↔
      b 0 + b 1 = 0 ∧ (b 0).natAbs + (b 1).natAbs = k ∧ b 0 ≠ 0 := by
  rw [nzZeroSumTuples2, Finset.mem_filter, mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
  tauto

theorem nzZeroSumCount2_eq (k : ℕ) :
    (nzZeroSumCount2 k : ℤ) = PowerSeries.coeff k (zeroSumSeries 2 - 1) := by
  rw [map_sub, coeff_zeroSumSeries, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst hk
    have hemp : nzZeroSumTuples2 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [mem_nzZeroSumTuples2] at hb
      omega
    rw [nzZeroSumCount2, hemp, Finset.card_empty, zeroSumCount_two_even 0]
    norm_num
  · have heq : nzZeroSumTuples2 k = zeroSumTuples 2 k := by
      ext b
      rw [mem_nzZeroSumTuples2, mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hb0 ↦ hk (by omega)⟩⟩
    rw [nzZeroSumCount2, heq, ← zeroSumCount_def, ite_eq_right hk, sub_zero]

/-- Zero-sum `3`-tuples of `ℓ¹`-norm `k` with nonzero outer coordinates `b 0 ≠ 0` and `b 2 ≠ 0`. -/
def nzEndsZeroSumTuples3 (k : ℕ) : Finset (Fin 3 → ℤ) :=
  (zeroSumTuples 3 k).filter fun b ↦ b 0 ≠ 0 ∧ b 2 ≠ 0

/-- Cardinality of `nzEndsZeroSumTuples3 k`. -/
def nzEndsZeroSumCount3 (k : ℕ) : ℕ :=
  (nzEndsZeroSumTuples3 k).card

@[simp]
theorem mem_nzEndsZeroSumTuples3 {k : ℕ} {b : Fin 3 → ℤ} :
    b ∈ nzEndsZeroSumTuples3 k ↔
      b 0 + b 1 + b 2 = 0 ∧ (b 0).natAbs + (b 1).natAbs + (b 2).natAbs = k ∧
        b 0 ≠ 0 ∧ b 2 ≠ 0 := by
  rw [nzEndsZeroSumTuples3, Finset.mem_filter, mem_zeroSumTuples,
    Fin.sum_univ_three, Fin.sum_univ_three]
  tauto

theorem nzEndsZeroSumCount3_eq (k : ℕ) :
    (nzEndsZeroSumCount3 k : ℤ) =
      PowerSeries.coeff k (zeroSumSeries 3 - 2 * zeroSumSeries 2 + 1) := by
  rw [map_add, map_sub, coeff_zeroSumSeries,
    show (2 : ℤ⟦X⟧) * zeroSumSeries 2 = PowerSeries.C (2 : ℤ) * zeroSumSeries 2 by simp,
    PowerSeries.coeff_C_mul, coeff_zeroSumSeries, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst hk
    have hemp : nzEndsZeroSumTuples3 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [mem_nzEndsZeroSumTuples3] at hb
      omega
    rw [nzEndsZeroSumCount3, hemp, Finset.card_empty,
      show (0 : ℕ) = 2 * 0 by rfl, zeroSumCount_three_even 0, zeroSumCount_two_even 0]
    norm_num
  · have hsplit1 : (zeroSumTuples 3 k).card =
        ((zeroSumTuples 3 k).filter fun b ↦ b 0 = 0).card +
          ((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hsplit2 : ((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).card =
        (((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).filter fun b ↦ b 2 = 0).card +
          (((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).filter fun b ↦ ¬ b 2 = 0).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hc1 : ((zeroSumTuples 3 k).filter fun b ↦ b 0 = 0).card = zeroSumCount 2 k := by
      rw [zeroSumCount_def]
      refine Finset.card_bij (fun b _ ↦ ![b 1, b 2]) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter, mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three] at hb
        rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_filter] at hb₁ hb₂
        have h0 : b₁ 1 = b₂ 1 := congrFun heq 0
        have h2 : b₁ 2 = b₂ 2 := congrFun heq 1
        funext i; fin_cases i <;> simp [hb₁.2, hb₂.2, h0, h2]
      · intro c hc
        rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two] at hc
        refine ⟨![0, c 0, c 1], ?_, ?_⟩
        · rw [Finset.mem_filter, mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Int.natAbs_zero, zero_add]
          exact ⟨⟨hc.1, hc.2⟩, trivial⟩
        · funext i; fin_cases i <;> rfl
    have hc2 : (((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).filter fun b ↦ b 2 = 0).card =
        zeroSumCount 2 k := by
      rw [zeroSumCount_def]
      refine Finset.card_bij (fun b _ ↦ ![b 0, b 1]) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_filter, mem_zeroSumTuples,
          Fin.sum_univ_three, Fin.sum_univ_three] at hb
        rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_filter] at hb₁ hb₂
        have h0 : b₁ 0 = b₂ 0 := congrFun heq 0
        have h1 : b₁ 1 = b₂ 1 := congrFun heq 1
        funext i; fin_cases i <;> simp [hb₁.2, hb₂.2, h0, h1]
      · intro c hc
        rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two] at hc
        refine ⟨![c 0, c 1, 0], ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter, mem_zeroSumTuples,
            Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Int.natAbs_zero, add_zero]
          refine ⟨⟨⟨hc.1, hc.2⟩, fun hc0 ↦ hk (by omega)⟩, trivial⟩
        · funext i; fin_cases i <;> rfl
    have hc3 : (((zeroSumTuples 3 k).filter fun b ↦ ¬ b 0 = 0).filter fun b ↦ ¬ b 2 = 0) =
        nzEndsZeroSumTuples3 k := by
      ext b
      simp only [nzEndsZeroSumTuples3, Finset.mem_filter]
      tauto
    rw [nzEndsZeroSumCount3, ← hc3, ite_eq_right hk, add_zero, zeroSumCount_def (k := 3),
      hsplit1, hsplit2, hc1, hc2]
    push_cast
    ring

end ConvolutionHelpers

/-! ### 2. Reduced Walk Series for `m = 0, 2, 4` -/

section LowTSeries

/-- Exact reduced walk count at `m = 0` on `VirtHeisenberg` with `bodartMultiset`. -/
theorem reducedWalkCount_bodart_zero_eq (n : ℕ) :
    reducedWalkCount genX genT 8 0 n = zeroSumCount 1 n := by
  rw [reducedWalkCount_def, pow_zero, one_mul, zeroSumCount_def]
  congr 1
  ext a
  rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_zero_eq_one_iff,
    mem_zeroSumTuples, zero_add, Fin.sum_univ_one (f := a)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- `reducedWalkSeries genX genT 8 0 = zeroSumSeries 1`. -/
theorem reducedWalkSeries_bodart_zero_eq :
    reducedWalkSeries genX genT 8 0 = zeroSumSeries 1 := by
  ext n
  rw [coeff_reducedWalkSeries, coeff_zeroSumSeries, reducedWalkCount_bodart_zero_eq]

/-- `reducedWalkSeries genX genT 8 0` is integer D-finite. -/
theorem isIntDFinite_reducedWalkSeries_zero :
    PowerSeries.IsIntDFinite (reducedWalkSeries genX genT 8 0) := by
  rw [reducedWalkSeries_bodart_zero_eq]
  exact isIntDFinite_zeroSumSeries_one

/-- Exact reduced walk count at `m = 2` on `VirtHeisenberg` with `bodartMultiset`. -/
theorem reducedWalkCount_bodart_two_eq (n : ℕ) :
    reducedWalkCount genX genT 8 2 n = 8 ^ 2 * (if 2 ≤ n then zeroSumCount 2 (n - 2) else 0) := by
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, reducedWalkCount_def, zeroSumCount_def]
    congr 1
    refine Finset.card_bij (fun a _ ↦ ![a 0, a 2]) ?_ ?_ ?_
    · intro a ha
      rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_two_eq_one_iff,
        Fin.sum_univ_three] at ha
      rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval,
        altWordEval_two_eq_one_iff] at ha₁ ha₂
      have h0 : a₁ 0 = a₂ 0 := congrFun heq 0
      have h2 : a₁ 2 = a₂ 2 := congrFun heq 1
      funext i; fin_cases i <;> simp [ha₁.2.2, ha₂.2.2, h0, h2]
    · intro b hb
      rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two] at hb
      refine ⟨![b 0, 0, b 1], ?_, ?_⟩
      · rw [mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval, altWordEval_two_eq_one_iff,
          Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Int.natAbs_zero]
        refine ⟨by omega, by omega, trivial⟩
      · funext i; fin_cases i <;> rfl
  · rw [ite_eq_right hn, mul_zero]
    exact reducedWalkCount_eq_zero_of_lt genX genT 8 (by omega)

/-- Closed-form series identity `R_2(X) = 8² X² G_2(X)`. -/
theorem reducedWalkSeries_bodart_two_eq :
    reducedWalkSeries genX genT 8 2 =
      PowerSeries.C (8 ^ 2 : ℤ) * (PowerSeries.X ^ 2 * zeroSumSeries 2) := by
  ext n
  rw [coeff_reducedWalkSeries, reducedWalkCount_bodart_two_eq, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', coeff_zeroSumSeries]
  split_ifs <;> simp

/-- `reducedWalkSeries genX genT 8 2` is integer D-finite. -/
theorem isIntDFinite_reducedWalkSeries_two :
    PowerSeries.IsIntDFinite (reducedWalkSeries genX genT 8 2) := by
  rw [reducedWalkSeries_bodart_two_eq]
  have hx2 : PowerSeries.IsIntDFinite (PowerSeries.X ^ 2 : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_pow]
    exact PowerSeries.IsIntDFinite.polynomial (Polynomial.X ^ 2 : ℤ[X])
  have hsmul : PowerSeries.C (8 ^ 2 : ℤ) * (PowerSeries.X ^ 2 * zeroSumSeries 2) =
      (8 ^ 2 : ℤ) • (PowerSeries.X ^ 2 * zeroSumSeries 2) := by
    ext m; simp
  rw [hsmul]
  exact PowerSeries.IsIntDFinite.smul (8 ^ 2 : ℤ) (hx2.mul isIntDFinite_zeroSumSeries_two)

/-- Exact reduced walk count at `m = 4` on `VirtHeisenberg` with `bodartMultiset`. -/
theorem reducedWalkCount_bodart_four_eq (n : ℕ) :
    reducedWalkCount genX genT 8 4 n =
      8 ^ 4 * (if 4 ≤ n then zeroSumCount 3 (n - 4) +
        ∑ p ∈ antidiagonal (n - 4),
          nzZeroSumCount2 p.1 * zeroSumCount 2 p.2 else 0) := by
  by_cases hn : 4 ≤ n
  · rw [ite_eq_left hn, reducedWalkCount_def]
    congr 1
    have hsplit : (reducedSkeletons genX genT 4 n).card =
        ((reducedSkeletons genX genT 4 n).filter fun a ↦ a 1 = 0).card +
          ((reducedSkeletons genX genT 4 n).filter fun a ↦ ¬ a 1 = 0).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hc1 : ((reducedSkeletons genX genT 4 n).filter fun a ↦ a 1 = 0).card =
        zeroSumCount 3 (n - 4) := by
      rw [zeroSumCount_def]
      refine Finset.card_bij (fun a _ ↦ ![a 0, a 2, a 4]) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter, mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval,
          altWordEval_four_eq_one_iff, Fin.sum_univ_five] at ha
        rw [mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_filter, mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval,
          altWordEval_four_eq_one_iff] at ha₁ ha₂
        have h0 : a₁ 0 = a₂ 0 := congrFun heq 0
        have h2 : a₁ 2 = a₂ 2 := congrFun heq 1
        have h4 : a₁ 4 = a₂ 4 := congrFun heq 2
        funext i; fin_cases i <;> simp [ha₁.2, ha₂.2, h0, h2, h4]; omega
      · intro b hb
        rw [mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three] at hb
        refine ⟨![b 0, 0, b 1, 0, b 2], ?_, ?_⟩
        · rw [Finset.mem_filter, mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval,
            altWordEval_four_eq_one_iff, Fin.sum_univ_five]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Int.natAbs_zero]
          refine ⟨⟨by omega, by omega, by omega, Or.inl trivial⟩, trivial⟩
        · funext i; fin_cases i <;> rfl
    have hc2 : ((reducedSkeletons genX genT 4 n).filter fun a ↦ ¬ a 1 = 0).card =
        ∑ p ∈ antidiagonal (n - 4),
          nzZeroSumCount2 p.1 * zeroSumCount 2 p.2 := by
      have heq : ((reducedSkeletons genX genT 4 n).filter fun a ↦ ¬ a 1 = 0) =
          (antidiagonal (n - 4)).biUnion fun p ↦
            (nzZeroSumTuples2 p.1 ×ˢ zeroSumTuples 2 p.2).image fun q ↦
              ![q.2 0, q.1 0, 0, q.1 1, q.2 1] := by
        ext a
        rw [Finset.mem_filter, mem_reducedSkeletons, altEval_virtHeisenberg_eq_altWordEval,
          altWordEval_four_eq_one_iff, Fin.sum_univ_five, Finset.mem_biUnion]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hlen, hx, hy, hdeg⟩, ha1⟩
          have ha2 : a 2 = 0 := by rcases hdeg with h1 | h2 | h3 <;> omega
          refine ⟨((a 1).natAbs + (a 3).natAbs, (a 0).natAbs + (a 4).natAbs),
            mem_antidiagonal.mpr (by omega), Finset.mem_image.mpr ?_⟩
          refine ⟨(![a 1, a 3], ![a 0, a 4]), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [mem_nzZeroSumTuples2]
            change a 1 + a 3 = 0 ∧
              (a 1).natAbs + (a 3).natAbs = (a 1).natAbs + (a 3).natAbs ∧ a 1 ≠ 0
            omega
          · rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
            change a 0 + a 4 = 0 ∧ (a 0).natAbs + (a 4).natAbs = (a 0).natAbs + (a 4).natAbs
            omega
          · funext i; fin_cases i <;> simp [ha2]
        · rintro ⟨p, hp, hmem⟩
          rw [mem_antidiagonal] at hp
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨⟨b, c⟩, hbc, rfl⟩
          rw [Finset.mem_product, mem_nzZeroSumTuples2, mem_zeroSumTuples,
            Fin.sum_univ_two, Fin.sum_univ_two] at hbc
          dsimp only at hbc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
            Int.natAbs_zero]
          exact ⟨⟨by omega, by omega, hbc.1.1, Or.inr (Or.inl trivial)⟩, hbc.1.2.2⟩
      rw [heq]
      refine card_convImage nzZeroSumTuples2 (zeroSumTuples 2)
        (fun b c ↦ ![c 0, b 0, 0, b 1, c 1])
        (fun h ↦ ⟨funext fun i ↦ by fin_cases i <;> [exact congrFun h 1; exact congrFun h 3],
          funext fun i ↦ by fin_cases i <;> [exact congrFun h 0; exact congrFun h 4]⟩)
        (fun b ↦ (b 0).natAbs + (b 1).natAbs) (fun c ↦ (c 0).natAbs + (c 1).natAbs)
        (fun h ↦ (mem_nzZeroSumTuples2.mp h).2.1)
        (fun h ↦ by simpa [Fin.sum_univ_two] using (mem_zeroSumTuples.mp h).2)
        (n - 4)
    rw [hsplit, hc1, hc2]
  · rw [ite_eq_right hn, mul_zero]
    exact reducedWalkCount_eq_zero_of_lt genX genT 8 (by omega)

/-- Closed-form series identity for `reducedWalkSeries genX genT 8 4`. -/
theorem reducedWalkSeries_bodart_four_eq :
    reducedWalkSeries genX genT 8 4 =
      PowerSeries.C (8 ^ 4 : ℤ) *
        (PowerSeries.X ^ 4 * (zeroSumSeries 3 + (zeroSumSeries 2 - 1) * zeroSumSeries 2)) := by
  ext n
  rw [coeff_reducedWalkSeries, reducedWalkCount_bodart_four_eq, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hn
  · simp only [map_add, PowerSeries.coeff_mul, coeff_zeroSumSeries, nzZeroSumCount2_eq,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  · simp

/-- `reducedWalkSeries genX genT 8 4` is integer D-finite. -/
theorem isIntDFinite_reducedWalkSeries_four :
    PowerSeries.IsIntDFinite (reducedWalkSeries genX genT 8 4) := by
  rw [reducedWalkSeries_bodart_four_eq]
  have hx4 : PowerSeries.IsIntDFinite (PowerSeries.X ^ 4 : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_pow]
    exact PowerSeries.IsIntDFinite.polynomial (Polynomial.X ^ 4 : ℤ[X])
  have hinner : PowerSeries.IsIntDFinite
      (zeroSumSeries 3 + (zeroSumSeries 2 - 1) * zeroSumSeries 2) :=
    isIntDFinite_zeroSumSeries_three.add
      ((isIntDFinite_zeroSumSeries_two.sub PowerSeries.IsIntDFinite.one).mul
        isIntDFinite_zeroSumSeries_two)
  have hsmul : PowerSeries.C (8 ^ 4 : ℤ) *
      (PowerSeries.X ^ 4 * (zeroSumSeries 3 + (zeroSumSeries 2 - 1) * zeroSumSeries 2)) =
      (8 ^ 4 : ℤ) •
        (PowerSeries.X ^ 4 * (zeroSumSeries 3 + (zeroSumSeries 2 - 1) * zeroSumSeries 2)) := by
    ext m; simp
  rw [hsmul]
  exact PowerSeries.IsIntDFinite.smul (8 ^ 4 : ℤ) (hx4.mul hinner)

end LowTSeries

/-! ### 3. Consecutive vs. Non-Consecutive Six-`t` Decomposition -/

section ConsecSixSeries

/-- Reduced `6`-`t` skeletons with at least one consecutive `tt` pair (`a i = 0` for some
`1 ≤ i ≤ 5`). -/
noncomputable def consecSixSkeletons (n : ℕ) : Finset (Fin 7 → ℤ) :=
  (reducedSkeletons genX genT 6 n).filter fun a ↦ ∃ i : Fin 5, a i.succ.castSucc = 0

/-- Reduced `6`-`t` skeletons with no consecutive `tt` pair (`a i ≠ 0` for all `1 ≤ i ≤ 5`). -/
noncomputable def nonConsecSixSkeletons (n : ℕ) : Finset (Fin 7 → ℤ) :=
  (reducedSkeletons genX genT 6 n).filter fun a ↦ ∀ i : Fin 5, a i.succ.castSucc ≠ 0

theorem mem_consecSixSkeletons {n : ℕ} {a : Fin 7 → ℤ} :
    a ∈ consecSixSkeletons n ↔
      6 + ∑ i : Fin 7, (a i).natAbs = n ∧
        a 0 + a 2 + a 4 + a 6 = 0 ∧ a 1 + a 3 + a 5 = 0 ∧ a 1 * a 2 = a 4 * a 5 ∧
        (a 1 = 0 ∨ a 2 = 0 ∨ a 3 = 0 ∨ a 4 = 0 ∨ a 5 = 0) := by
  rw [consecSixSkeletons, Finset.mem_filter, mem_reducedSkeletons,
    altEval_virtHeisenberg_eq_altWordEval, altWordEval_six_eq_one_iff]
  constructor
  · rintro ⟨⟨hlen, hx, hy, hhyp⟩, ⟨i, hi⟩⟩
    refine ⟨hlen, by omega, hy, hhyp, ?_⟩
    fin_cases i <;> simp_all
  · rintro ⟨hlen, hx, hy, hhyp, hzero⟩
    refine ⟨⟨hlen, by omega, hy, hhyp⟩, ?_⟩
    rcases hzero with h1 | h2 | h3 | h4 | h5
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · exact ⟨3, h4⟩
    · exact ⟨4, h5⟩

theorem mem_nonConsecSixSkeletons {n : ℕ} {a : Fin 7 → ℤ} :
    a ∈ nonConsecSixSkeletons n ↔
      6 + ∑ i : Fin 7, (a i).natAbs = n ∧
        a 0 + a 2 + a 4 + a 6 = 0 ∧ a 1 + a 3 + a 5 = 0 ∧ a 1 * a 2 = a 4 * a 5 ∧
        a 1 ≠ 0 ∧ a 2 ≠ 0 ∧ a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 5 ≠ 0 := by
  rw [nonConsecSixSkeletons, Finset.mem_filter, mem_reducedSkeletons,
    altEval_virtHeisenberg_eq_altWordEval, altWordEval_six_eq_one_iff]
  constructor
  · rintro ⟨⟨hlen, hx, hy, hhyp⟩, hnz⟩
    exact ⟨hlen, by omega, hy, hhyp,
      hnz 0, hnz 1, hnz 2, hnz 3, hnz 4⟩
  · rintro ⟨hlen, hx, hy, hhyp, h1, h2, h3, h4, h5⟩
    refine ⟨⟨hlen, by omega, hy, hhyp⟩, fun i ↦ ?_⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- Generating series of `x`-reduced closed walks with six `t`-letters including at least one
consecutive `tt` pair. -/
noncomputable def consecSixWalkSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((8 ^ 6 * (consecSixSkeletons n).card : ℕ) : ℤ)

/-- Generating series of `x`-reduced closed walks with six non-consecutive `t`-letters. -/
noncomputable def nonConsecSixWalkSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((8 ^ 6 * (nonConsecSixSkeletons n).card : ℕ) : ℤ)

@[simp]
theorem coeff_consecSixWalkSeries (n : ℕ) :
    PowerSeries.coeff n consecSixWalkSeries = ((8 ^ 6 * (consecSixSkeletons n).card : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_nonConsecSixWalkSeries (n : ℕ) :
    PowerSeries.coeff n nonConsecSixWalkSeries =
      ((8 ^ 6 * (nonConsecSixSkeletons n).card : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Decomposition `R_6(X) = consecSixWalkSeries + nonConsecSixWalkSeries`. -/
theorem reducedWalkSeries_bodart_six_eq_add :
    reducedWalkSeries genX genT 8 6 = consecSixWalkSeries + nonConsecSixWalkSeries := by
  ext n
  rw [coeff_reducedWalkSeries, reducedWalkCount_def, map_add, coeff_consecSixWalkSeries,
    coeff_nonConsecSixWalkSeries, ← Nat.cast_add, ← Nat.mul_add]
  congr 2
  have hpart := Finset.card_filter_add_card_filter_not
    (s := reducedSkeletons genX genT 6 n) (p := fun a ↦ ∃ i : Fin 5, a i.succ.castSucc = 0)
  have hfilt :
      ((reducedSkeletons genX genT 6 n).filter fun a ↦ ¬ ∃ i : Fin 5, a i.succ.castSucc = 0) =
        nonConsecSixSkeletons n := by
    refine Finset.filter_congr fun a _ ↦ ?_
    push Not; rfl
  rw [hfilt] at hpart
  exact hpart.symm

private lemma card_consecSix_SA {n : ℕ} (hn : 6 ≤ n) :
    ((consecSixSkeletons n).filter fun a ↦ a 1 = 0 ∧ a 5 = 0).card = zeroSumCount 4 (n - 6) := by
  rw [zeroSumCount_def]
  refine Finset.card_bij (fun a _ ↦ ![a 0, a 2, a 4, a 6]) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven] at ha
    rw [mem_zeroSumTuples, Fin.sum_univ_four, Fin.sum_univ_four]
    change a 0 + a 2 + a 4 + a 6 = 0 ∧
      (a 0).natAbs + (a 2).natAbs + (a 4).natAbs + (a 6).natAbs = n - 6
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, mem_consecSixSkeletons] at ha₁ ha₂
    have h0 : a₁ 0 = a₂ 0 := congrFun heq 0
    have h2 : a₁ 2 = a₂ 2 := congrFun heq 1
    have h4 : a₁ 4 = a₂ 4 := congrFun heq 2
    have h6 : a₁ 6 = a₂ 6 := congrFun heq 3
    funext i; fin_cases i <;> simp [ha₁.2, ha₂.2, h0, h2, h4, h6]; omega
  · intro b hb
    rw [mem_zeroSumTuples, Fin.sum_univ_four, Fin.sum_univ_four] at hb
    refine ⟨![b 0, 0, b 1, 0, b 2, 0, b 3], ?_, ?_⟩
    · rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven]
      change (6 + ((b 0).natAbs + (0 : ℤ).natAbs + (b 1).natAbs + (0 : ℤ).natAbs +
          (b 2).natAbs + (0 : ℤ).natAbs + (b 3).natAbs) = n ∧
        b 0 + b 1 + b 2 + b 3 = 0 ∧ (0 : ℤ) + 0 + 0 = 0 ∧ (0 : ℤ) * b 1 = b 2 * 0 ∧
        ((0 : ℤ) = 0 ∨ b 1 = 0 ∨ (0 : ℤ) = 0 ∨ b 2 = 0 ∨ (0 : ℤ) = 0)) ∧
        (0 : ℤ) = 0 ∧ (0 : ℤ) = 0
      simp only [Int.natAbs_zero, zero_mul, mul_zero]
      exact ⟨⟨by omega, hb.1, rfl, trivial, Or.inl trivial⟩, trivial, trivial⟩
    · funext i; fin_cases i <;> rfl

private lemma card_consecSix_SB (n : ℕ) :
    ((consecSixSkeletons n).filter fun a ↦ a 1 = 0 ∧ a 5 ≠ 0).card =
      ∑ p ∈ antidiagonal (n - 6),
        zeroSumCount 3 p.1 * nzZeroSumCount2 p.2 := by
  have heq : ((consecSixSkeletons n).filter fun a ↦ a 1 = 0 ∧ a 5 ≠ 0) =
      (antidiagonal (n - 6)).biUnion fun p ↦
        (zeroSumTuples 3 p.1 ×ˢ nzZeroSumTuples2 p.2).image fun q ↦
          ![q.1 0, 0, q.1 1, q.2 0, 0, q.2 1, q.1 2] := by
    ext a
    rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlen, hx, hy, hhyp, _⟩, ha1, ha5⟩
      have ha4 : a 4 = 0 := by
        rw [ha1, zero_mul] at hhyp
        exact (mul_eq_zero.mp hhyp.symm).resolve_right ha5
      refine ⟨((a 0).natAbs + (a 2).natAbs + (a 6).natAbs, (a 3).natAbs + (a 5).natAbs),
        mem_antidiagonal.mpr (by omega), Finset.mem_image.mpr ?_⟩
      refine ⟨(![a 0, a 2, a 6], ![a 3, a 5]), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three]
        change a 0 + a 2 + a 6 = 0 ∧
          (a 0).natAbs + (a 2).natAbs + (a 6).natAbs =
            (a 0).natAbs + (a 2).natAbs + (a 6).natAbs
        omega
      · rw [mem_nzZeroSumTuples2]
        change a 3 + a 5 = 0 ∧
          (a 3).natAbs + (a 5).natAbs = (a 3).natAbs + (a 5).natAbs ∧ a 3 ≠ 0
        omega
      · funext i; fin_cases i <;> simp [ha1, ha4]
    · rintro ⟨p, hp, hmem⟩
      rw [mem_antidiagonal] at hp
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨b, c⟩, hbc, rfl⟩
      rw [Finset.mem_product, mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three,
        mem_nzZeroSumTuples2] at hbc
      dsimp only at hbc
      change (6 + ((b 0).natAbs + (0 : ℤ).natAbs + (b 1).natAbs + (c 0).natAbs +
          (0 : ℤ).natAbs + (c 1).natAbs + (b 2).natAbs) = n ∧
        b 0 + b 1 + 0 + b 2 = 0 ∧ 0 + c 0 + c 1 = 0 ∧ 0 * b 1 = 0 * c 1 ∧
        ((0 : ℤ) = 0 ∨ b 1 = 0 ∨ c 0 = 0 ∨ (0 : ℤ) = 0 ∨ c 1 = 0)) ∧
        (0 : ℤ) = 0 ∧ c 1 ≠ 0
      simp only [Int.natAbs_zero, zero_mul]
      exact ⟨⟨by omega, by omega, by omega, trivial, Or.inl trivial⟩, trivial, by omega⟩
  rw [heq]
  refine card_convImage (zeroSumTuples 3) nzZeroSumTuples2
    (fun b c ↦ ![b 0, 0, b 1, c 0, 0, c 1, b 2])
    (fun h ↦ ⟨funext fun i ↦ by
        fin_cases i
        · exact congrFun h 0
        · exact congrFun h 2
        · exact congrFun h 6,
      funext fun i ↦ by
        fin_cases i
        · exact congrFun h 3
        · exact congrFun h 5⟩)
    (fun b ↦ (b 0).natAbs + (b 1).natAbs + (b 2).natAbs)
    (fun c ↦ (c 0).natAbs + (c 1).natAbs)
    (fun h ↦ by simpa [Fin.sum_univ_three] using (mem_zeroSumTuples.mp h).2)
    (fun h ↦ (mem_nzZeroSumTuples2.mp h).2.1)
    (n - 6)

private lemma card_consecSix_SC (n : ℕ) :
    ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 = 0).card =
      ∑ p ∈ antidiagonal (n - 6),
        zeroSumCount 3 p.1 * nzZeroSumCount2 p.2 := by
  have heq : ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 = 0) =
      (antidiagonal (n - 6)).biUnion fun p ↦
        (zeroSumTuples 3 p.1 ×ˢ nzZeroSumTuples2 p.2).image fun q ↦
          ![q.1 0, q.2 0, 0, q.2 1, q.1 1, 0, q.1 2] := by
    ext a
    rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlen, hx, hy, hhyp, _⟩, ha1, ha5⟩
      have ha2 : a 2 = 0 := by
        rw [ha5, mul_zero] at hhyp
        exact (mul_eq_zero.mp hhyp).resolve_left ha1
      refine ⟨((a 0).natAbs + (a 4).natAbs + (a 6).natAbs, (a 1).natAbs + (a 3).natAbs),
        mem_antidiagonal.mpr (by omega), Finset.mem_image.mpr ?_⟩
      refine ⟨(![a 0, a 4, a 6], ![a 1, a 3]), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three]
        change a 0 + a 4 + a 6 = 0 ∧
          (a 0).natAbs + (a 4).natAbs + (a 6).natAbs =
            (a 0).natAbs + (a 4).natAbs + (a 6).natAbs
        omega
      · rw [mem_nzZeroSumTuples2]
        change a 1 + a 3 = 0 ∧
          (a 1).natAbs + (a 3).natAbs = (a 1).natAbs + (a 3).natAbs ∧ a 1 ≠ 0
        omega
      · funext i; fin_cases i <;> simp [ha2, ha5]
    · rintro ⟨p, hp, hmem⟩
      rw [mem_antidiagonal] at hp
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨b, c⟩, hbc, rfl⟩
      rw [Finset.mem_product, mem_zeroSumTuples, Fin.sum_univ_three, Fin.sum_univ_three,
        mem_nzZeroSumTuples2] at hbc
      dsimp only at hbc
      change (6 + ((b 0).natAbs + (c 0).natAbs + (0 : ℤ).natAbs + (c 1).natAbs +
          (b 1).natAbs + (0 : ℤ).natAbs + (b 2).natAbs) = n ∧
        b 0 + 0 + b 1 + b 2 = 0 ∧ c 0 + c 1 + 0 = 0 ∧ c 0 * 0 = b 1 * 0 ∧
        (c 0 = 0 ∨ (0 : ℤ) = 0 ∨ c 1 = 0 ∨ b 1 = 0 ∨ (0 : ℤ) = 0)) ∧
        c 0 ≠ 0 ∧ (0 : ℤ) = 0
      simp only [Int.natAbs_zero, mul_zero]
      exact ⟨⟨by omega, by omega, by omega, trivial, Or.inr (Or.inl trivial)⟩,
        hbc.2.2.2, trivial⟩
  rw [heq]
  refine card_convImage (zeroSumTuples 3) nzZeroSumTuples2
    (fun b c ↦ ![b 0, c 0, 0, c 1, b 1, 0, b 2])
    (fun h ↦ ⟨funext fun i ↦ by
        fin_cases i
        · exact congrFun h 0
        · exact congrFun h 4
        · exact congrFun h 6,
      funext fun i ↦ by
        fin_cases i
        · exact congrFun h 1
        · exact congrFun h 3⟩)
    (fun b ↦ (b 0).natAbs + (b 1).natAbs + (b 2).natAbs)
    (fun c ↦ (c 0).natAbs + (c 1).natAbs)
    (fun h ↦ by simpa [Fin.sum_univ_three] using (mem_zeroSumTuples.mp h).2)
    (fun h ↦ (mem_nzZeroSumTuples2.mp h).2.1)
    (n - 6)

private lemma card_consecSix_SD (n : ℕ) :
    ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 = 0).card =
      ∑ p ∈ antidiagonal (n - 6),
        nzEndsZeroSumCount3 p.1 * zeroSumCount 2 p.2 := by
  have heq : ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 = 0) =
      (antidiagonal (n - 6)).biUnion fun p ↦
        (nzEndsZeroSumTuples3 p.1 ×ˢ zeroSumTuples 2 p.2).image fun q ↦
          ![q.2 0, q.1 0, 0, q.1 1, 0, q.1 2, q.2 1] := by
    ext a
    rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlen, hx, hy, hhyp, _⟩, ha1, ha5, ha2⟩
      have ha4 : a 4 = 0 := by
        rw [ha2, mul_zero] at hhyp
        exact (mul_eq_zero.mp hhyp.symm).resolve_right ha5
      refine ⟨((a 1).natAbs + (a 3).natAbs + (a 5).natAbs, (a 0).natAbs + (a 6).natAbs),
        mem_antidiagonal.mpr (by omega), Finset.mem_image.mpr ?_⟩
      refine ⟨(![a 1, a 3, a 5], ![a 0, a 6]), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_nzEndsZeroSumTuples3]
        change a 1 + a 3 + a 5 = 0 ∧
          (a 1).natAbs + (a 3).natAbs + (a 5).natAbs =
            (a 1).natAbs + (a 3).natAbs + (a 5).natAbs ∧ a 1 ≠ 0 ∧ a 5 ≠ 0
        omega
      · rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
        change a 0 + a 6 = 0 ∧ (a 0).natAbs + (a 6).natAbs = (a 0).natAbs + (a 6).natAbs
        omega
      · funext i; fin_cases i <;> simp [ha2, ha4]
    · rintro ⟨p, hp, hmem⟩
      rw [mem_antidiagonal] at hp
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨b, c⟩, hbc, rfl⟩
      rw [Finset.mem_product, mem_nzEndsZeroSumTuples3, mem_zeroSumTuples,
        Fin.sum_univ_two, Fin.sum_univ_two] at hbc
      dsimp only at hbc
      change (6 + ((c 0).natAbs + (b 0).natAbs + (0 : ℤ).natAbs + (b 1).natAbs +
          (0 : ℤ).natAbs + (b 2).natAbs + (c 1).natAbs) = n ∧
        c 0 + 0 + 0 + c 1 = 0 ∧ b 0 + b 1 + b 2 = 0 ∧ b 0 * 0 = 0 * b 2 ∧
        (b 0 = 0 ∨ (0 : ℤ) = 0 ∨ b 1 = 0 ∨ (0 : ℤ) = 0 ∨ b 2 = 0)) ∧
        b 0 ≠ 0 ∧ b 2 ≠ 0 ∧ (0 : ℤ) = 0
      simp only [Int.natAbs_zero, zero_mul, mul_zero]
      exact ⟨⟨by omega, by omega, hbc.1.1, trivial, Or.inr (Or.inl trivial)⟩,
        hbc.1.2.2.1, hbc.1.2.2.2, trivial⟩
  rw [heq]
  refine card_convImage nzEndsZeroSumTuples3 (zeroSumTuples 2)
    (fun b c ↦ ![c 0, b 0, 0, b 1, 0, b 2, c 1])
    (fun h ↦ ⟨funext fun i ↦ by
        fin_cases i
        · exact congrFun h 1
        · exact congrFun h 3
        · exact congrFun h 5,
      funext fun i ↦ by
        fin_cases i
        · exact congrFun h 0
        · exact congrFun h 6⟩)
    (fun b ↦ (b 0).natAbs + (b 1).natAbs + (b 2).natAbs)
    (fun c ↦ (c 0).natAbs + (c 1).natAbs)
    (fun h ↦ (mem_nzEndsZeroSumTuples3.mp h).2.1)
    (fun h ↦ by simpa [Fin.sum_univ_two] using (mem_zeroSumTuples.mp h).2)
    (n - 6)

private lemma card_consecSix_SE (n : ℕ) :
    ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 ≠ 0).card =
      ∑ p ∈ antidiagonal (n - 6),
        (∑ q ∈ antidiagonal p.1,
          nzZeroSumCount2 q.1 * nzZeroSumCount2 q.2) * zeroSumCount 2 p.2 := by
  let pairNZ (k : ℕ) : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (antidiagonal k).biUnion fun q ↦
      nzZeroSumTuples2 q.1 ×ˢ nzZeroSumTuples2 q.2
  have hpairNZ_card : ∀ k, (pairNZ k).card =
      ∑ q ∈ antidiagonal k,
        nzZeroSumCount2 q.1 * nzZeroSumCount2 q.2 := fun k ↦ by
    have heq : pairNZ k = (antidiagonal k).biUnion fun q ↦
        (nzZeroSumTuples2 q.1 ×ˢ nzZeroSumTuples2 q.2).image id := by
      ext x; simp [pairNZ]
    rw [heq]
    exact card_convImage nzZeroSumTuples2 nzZeroSumTuples2 (fun x y ↦ (x, y))
      (fun h ↦ Prod.mk.inj h)
      (fun b ↦ (b 0).natAbs + (b 1).natAbs) (fun c ↦ (c 0).natAbs + (c 1).natAbs)
      (fun h ↦ (mem_nzZeroSumTuples2.mp h).2.1) (fun h ↦ (mem_nzZeroSumTuples2.mp h).2.1) k
  have heq : ((consecSixSkeletons n).filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 ≠ 0) =
      (antidiagonal (n - 6)).biUnion fun p ↦
        (pairNZ p.1 ×ˢ zeroSumTuples 2 p.2).image fun q ↦
          ![q.2 0, q.1.1 0, q.1.2 0, 0, q.1.2 1, q.1.1 1, q.2 1] := by
    ext a
    rw [Finset.mem_filter, mem_consecSixSkeletons, Fin.sum_univ_seven, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlen, hx, hy, hhyp, hzero⟩, ha1, ha5, ha2⟩
      have ha4 : a 4 ≠ 0 := fun h4 ↦ by
        rw [h4, zero_mul] at hhyp
        exact mul_ne_zero ha1 ha2 hhyp
      have ha3 : a 3 = 0 := by
        rcases hzero with h | h | h | h | h
        · exact absurd h ha1
        · exact absurd h ha2
        · exact h
        · exact absurd h ha4
        · exact absurd h ha5
      have ha15 : a 1 + a 5 = 0 := by omega
      have ha24 : a 2 + a 4 = 0 := by
        have hfac : a 1 * (a 2 + a 4) = 0 := by
          have : a 5 = -a 1 := by omega
          rw [this] at hhyp
          linear_combination hhyp
        exact (mul_eq_zero.mp hfac).resolve_left ha1
      refine ⟨((a 1).natAbs + (a 5).natAbs + ((a 2).natAbs + (a 4).natAbs),
          (a 0).natAbs + (a 6).natAbs),
        mem_antidiagonal.mpr (by omega), Finset.mem_image.mpr ?_⟩
      refine ⟨((![a 1, a 5], ![a 2, a 4]), ![a 0, a 6]), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_biUnion]
        refine ⟨((a 1).natAbs + (a 5).natAbs, (a 2).natAbs + (a 4).natAbs),
          mem_antidiagonal.mpr rfl, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · rw [mem_nzZeroSumTuples2]
          change a 1 + a 5 = 0 ∧
            (a 1).natAbs + (a 5).natAbs = (a 1).natAbs + (a 5).natAbs ∧ a 1 ≠ 0
          omega
        · rw [mem_nzZeroSumTuples2]
          change a 2 + a 4 = 0 ∧
            (a 2).natAbs + (a 4).natAbs = (a 2).natAbs + (a 4).natAbs ∧ a 2 ≠ 0
          omega
      · rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two]
        change a 0 + a 6 = 0 ∧ (a 0).natAbs + (a 6).natAbs = (a 0).natAbs + (a 6).natAbs
        omega
      · funext i; fin_cases i <;> simp [ha3]
    · rintro ⟨p, hp, hmem⟩
      rw [mem_antidiagonal] at hp
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨⟨b, c⟩, e⟩, hbce, rfl⟩
      rw [Finset.mem_product, Finset.mem_biUnion] at hbce
      rcases hbce with ⟨⟨q, hq, hbc⟩, he⟩
      rw [mem_antidiagonal] at hq
      rw [Finset.mem_product, mem_nzZeroSumTuples2, mem_nzZeroSumTuples2] at hbc
      rw [mem_zeroSumTuples, Fin.sum_univ_two, Fin.sum_univ_two] at he
      dsimp only at hbc he
      change (6 + ((e 0).natAbs + (b 0).natAbs + (c 0).natAbs + (0 : ℤ).natAbs +
          (c 1).natAbs + (b 1).natAbs + (e 1).natAbs) = n ∧
        e 0 + c 0 + c 1 + e 1 = 0 ∧ b 0 + 0 + b 1 = 0 ∧ b 0 * c 0 = c 1 * b 1 ∧
        (b 0 = 0 ∨ c 0 = 0 ∨ (0 : ℤ) = 0 ∨ c 1 = 0 ∨ b 1 = 0)) ∧
        b 0 ≠ 0 ∧ b 1 ≠ 0 ∧ c 0 ≠ 0
      simp only [Int.natAbs_zero]
      have hhyp : b 0 * c 0 = c 1 * b 1 := by
        have hb1 : b 1 = -b 0 := by omega
        have hc1 : c 1 = -c 0 := by omega
        rw [hb1, hc1]; ring
      exact ⟨⟨by omega, by omega, by omega, hhyp, Or.inr (Or.inr (Or.inl trivial))⟩,
        hbc.1.2.2, by omega, hbc.2.2.2⟩
  rw [heq]
  have hc := card_convImage pairNZ (zeroSumTuples 2)
    (fun bc e ↦ ![e 0, bc.1 0, bc.2 0, 0, bc.2 1, bc.1 1, e 1])
    (fun h ↦ ⟨Prod.ext
        (funext fun i ↦ by fin_cases i <;> [exact congrFun h 1; exact congrFun h 5])
        (funext fun i ↦ by fin_cases i <;> [exact congrFun h 2; exact congrFun h 4]),
      funext fun i ↦ by fin_cases i <;> [exact congrFun h 0; exact congrFun h 6]⟩)
    (fun bc ↦ (bc.1 0).natAbs + (bc.1 1).natAbs + ((bc.2 0).natAbs + (bc.2 1).natAbs))
    (fun e ↦ (e 0).natAbs + (e 1).natAbs)
    (fun h ↦ by
      rw [Finset.mem_biUnion] at h
      rcases h with ⟨q, hq, hbc⟩
      rw [mem_antidiagonal] at hq
      rw [Finset.mem_product, mem_nzZeroSumTuples2, mem_nzZeroSumTuples2] at hbc
      omega)
    (fun h ↦ by simpa [Fin.sum_univ_two] using (mem_zeroSumTuples.mp h).2)
    (n - 6)
  rw [hc]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hpairNZ_card, zeroSumCount_def]

private lemma card_consecSixSkeletons_eq {n : ℕ} (hn : 6 ≤ n) :
    (consecSixSkeletons n).card =
      zeroSumCount 4 (n - 6) +
        2 * (∑ p ∈ antidiagonal (n - 6),
          zeroSumCount 3 p.1 * nzZeroSumCount2 p.2) +
        (∑ p ∈ antidiagonal (n - 6),
          nzEndsZeroSumCount3 p.1 * zeroSumCount 2 p.2) +
        (∑ p ∈ antidiagonal (n - 6),
          (∑ q ∈ antidiagonal p.1,
            nzZeroSumCount2 q.1 * nzZeroSumCount2 q.2) * zeroSumCount 2 p.2) := by
  let S := consecSixSkeletons n
  let SA := S.filter fun a ↦ a 1 = 0 ∧ a 5 = 0
  let SB := S.filter fun a ↦ a 1 = 0 ∧ a 5 ≠ 0
  let SC := S.filter fun a ↦ a 1 ≠ 0 ∧ a 5 = 0
  let SD := S.filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 = 0
  let SE := S.filter fun a ↦ a 1 ≠ 0 ∧ a 5 ≠ 0 ∧ a 2 ≠ 0
  have hS_union : S = SA ∪ (SB ∪ (SC ∪ (SD ∪ SE))) := by
    ext a
    simp only [SA, SB, SC, SD, SE, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd1 : Disjoint SA (SB ∪ (SC ∪ (SD ∪ SE))) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [SA, SB, SC, SD, SE, Finset.mem_union, Finset.mem_filter] at ha1 ha2; tauto
  have hd2 : Disjoint SB (SC ∪ (SD ∪ SE)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [SB, SC, SD, SE, Finset.mem_union, Finset.mem_filter] at ha1 ha2; tauto
  have hd3 : Disjoint SC (SD ∪ SE) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [SC, SD, SE, Finset.mem_union, Finset.mem_filter] at ha1 ha2; tauto
  have hd4 : Disjoint SD SE := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [SD, SE, Finset.mem_filter] at ha1 ha2; tauto
  change S.card = _
  rw [hS_union, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
    card_consecSix_SA hn, card_consecSix_SB, card_consecSix_SC,
    card_consecSix_SD, card_consecSix_SE]
  ring

/-- Closed-form series identity for `consecSixWalkSeries`. -/
theorem consecSixWalkSeries_eq :
    consecSixWalkSeries =
      PowerSeries.C (8 ^ 6 : ℤ) *
        (PowerSeries.X ^ 6 *
          (zeroSumSeries 4 +
            2 * (zeroSumSeries 3 * (zeroSumSeries 2 - 1)) +
            (zeroSumSeries 3 - 2 * zeroSumSeries 2 + 1) * zeroSumSeries 2 +
            (zeroSumSeries 2 - 1) ^ 2 * zeroSumSeries 2)) := by
  ext n
  rw [coeff_consecSixWalkSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : 6 ≤ n
  · have h2mul : ∀ f : ℤ⟦X⟧,
        PowerSeries.coeff (n - 6) ((2 : ℤ⟦X⟧) * f) = 2 * PowerSeries.coeff (n - 6) f := fun f ↦ by
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
    rw [ite_eq_left hn, card_consecSixSkeletons_eq hn]
    simp only [map_add, map_sub, h2mul, PowerSeries.coeff_mul, sq,
      coeff_zeroSumSeries, nzZeroSumCount2_eq, nzEndsZeroSumCount3_eq,
      Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hn, mul_zero]
    have hemp : consecSixSkeletons n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hlen := (mem_consecSixSkeletons.mp ha).1
      omega
    rw [hemp, Finset.card_empty, mul_zero, Nat.cast_zero]

/-- `consecSixWalkSeries` is integer D-finite. -/
theorem isIntDFinite_consecSixWalkSeries :
    PowerSeries.IsIntDFinite consecSixWalkSeries := by
  rw [consecSixWalkSeries_eq]
  have hx6 : PowerSeries.IsIntDFinite (PowerSeries.X ^ 6 : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_pow]
    exact PowerSeries.IsIntDFinite.polynomial (Polynomial.X ^ 6 : ℤ[X])
  have h2m1 : PowerSeries.IsIntDFinite (zeroSumSeries 2 - 1) :=
    isIntDFinite_zeroSumSeries_two.sub PowerSeries.IsIntDFinite.one
  have h3m2 : PowerSeries.IsIntDFinite (zeroSumSeries 3 - 2 * zeroSumSeries 2 + 1) := by
    have h2s : (2 : ℤ⟦X⟧) * zeroSumSeries 2 = (2 : ℤ) • zeroSumSeries 2 := by
      ext n; simp
    rw [h2s]
    exact (isIntDFinite_zeroSumSeries_three.sub
      (isIntDFinite_zeroSumSeries_two.smul 2)).add PowerSeries.IsIntDFinite.one
  have h2t : (2 : ℤ⟦X⟧) * (zeroSumSeries 3 * (zeroSumSeries 2 - 1)) =
      (2 : ℤ) • (zeroSumSeries 3 * (zeroSumSeries 2 - 1)) := by
    ext n; simp
  let inner : ℤ⟦X⟧ :=
    zeroSumSeries 4 +
      2 * (zeroSumSeries 3 * (zeroSumSeries 2 - 1)) +
      (zeroSumSeries 3 - 2 * zeroSumSeries 2 + 1) * zeroSumSeries 2 +
      (zeroSumSeries 2 - 1) ^ 2 * zeroSumSeries 2
  have hinner : PowerSeries.IsIntDFinite inner := by
    dsimp only [inner]
    rw [h2t, sq]
    exact ((isIntDFinite_zeroSumSeries_four.add
        ((isIntDFinite_zeroSumSeries_three.mul h2m1).smul 2)).add
      (h3m2.mul isIntDFinite_zeroSumSeries_two)).add
      ((h2m1.mul h2m1).mul isIntDFinite_zeroSumSeries_two)
  have hsmul : PowerSeries.C (8 ^ 6 : ℤ) * (PowerSeries.X ^ 6 * inner) =
      (8 ^ 6 : ℤ) • (PowerSeries.X ^ 6 * inner) := by
    ext m; simp
  rw [hsmul]
  exact PowerSeries.IsIntDFinite.smul (8 ^ 6 : ℤ) (hx6.mul hinner)

end ConsecSixSeries

end Papers.arxiv_2409_13395

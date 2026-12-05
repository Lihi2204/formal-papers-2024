module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Width
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Setup
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense Thin Rectangular Matrix Multiplication on the Word RAM

This module instantiates `Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct`
at tensor depth `L = 10 * m` to compute **all** `N^2` entries of an `(N × M) · (M × N)` integer
matrix product for `M ≤ N^{0.1}` in `O(N^2 log^2 N)` standard-basis Word-RAM instructions at word
width `O(log (N + A))`.

The key combinatorial estimate is that `k = m` maximizes the binomial summand
`Nat.choose (10 * m) k * 9 ^ (10 * m - k)` in `(1 + 9) ^ (10 * m) = 10 ^ (10 * m)`, whence
`10 ^ (10 * m) ≤ 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2`. Meanwhile `D m = 4 ^ m` while
`bandSize (10 * m) m ≤ 10 ^ (5 * m) ≤ (4 ^ m) ^ 9`, covering all inner dimensions `M ≤ N ^ (1/10)`
for sufficiently large `N` (`10 ^ 50 ≤ N`).

## Main definitions

* `allPairs`: canonical row-major list of all `N^2` coordinate pairs in `Fin N × Fin N`.
* `padInnerLeft`, `padInnerRight`: zero-padding of `N × M` and `M × N` matrices to inner
  dimension `D m = 4 ^ m`.

## Main results

* `ten_pow_le_four_mul_bandSize_sq`: `10 ^ (10 * m) ≤ 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2`.
* `dense_timeBound_le`: `QueriedProduct.timeBound` at `L = 10 * m` on all `N^2` queries is bounded
  by `O((Nat.log 2 N + 1)^2 * N^2)`.
* `dense_admissionWidth_le`: logarithmic admission width `≤ 128 * clog₂ (N + Q + A + 2)`.
* `dense_rect_matmul_runs`: complete Word-RAM execution computing all `N^2` entries of `X * Y`
  in `O((Nat.log 2 N + 1)^2 * N^2)` instructions.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Row-major full query list and matrix padding -/

/-- Canonical row-major enumeration of all `N * N` pairs `(i, j) : Fin N × Fin N`. -/
def allPairs (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)

/-- `allPairs N` has length `N ^ 2`. -/
theorem length_allPairs (N : ℕ) : (allPairs N).length = N ^ 2 := by
  simp [allPairs, List.length_flatMap, List.map_const', sq]

/-- Indexing into `allPairs N` at `i * N + j` returns `(i, j)`. -/
theorem get_allPairs (N : ℕ) (i j : Fin N) :
    (allPairs N).get ⟨i.val * N + j.val, by
      rw [length_allPairs, sq]
      have hi : i.val + 1 ≤ N := i.isLt
      nlinarith [j.isLt]⟩ = (i, j) := by
  have hmem : ∀ (l : List (Fin N)) (idx : ℕ) (hidx : idx < l.length * N),
      ((l.flatMap fun a => (List.finRange N).map fun b => (a, b))[idx]'(by
        simpa [List.length_flatMap, List.map_const'] using hidx)) =
      (l[idx / N]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
        ⟨idx % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hidx))⟩) := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons a t ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      by_cases hlt : idx < N
      · rw [List.getElem_append_left (by simp [hlt])]
        simp only [List.getElem_map, List.getElem_finRange]
        have hdiv : idx / N = 0 := Nat.div_eq_of_lt hlt
        have hmod : idx % N = idx := Nat.mod_eq_of_lt hlt
        simp [hdiv, hmod]
      · have hge : N ≤ idx := Nat.le_of_not_lt hlt
        have hpos : 0 < N := by
          by_contra h0
          have hN0 : N = 0 := by omega
          subst hN0
          simp at hidx
        rw [List.getElem_append_right (by simp [hge])]
        have hlen_t : idx - N < t.length * N := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hidx
          omega
        simp only [List.length_map, List.length_finRange]
        rw [ih (idx - N) hlen_t]
        have hdiv : idx / N = (idx - N) / N + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          rw [Nat.add_div_right _ hpos]
        have hmod : idx % N = (idx - N) % N := by
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          rw [Nat.add_mod_right]
        simp [hdiv, hmod]
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.val * N + j.val < (List.finRange N).length * N := by
    rw [List.length_finRange]
    have hi : i.val + 1 ≤ N := i.isLt
    nlinarith [j.isLt]
  have hget := hmem (List.finRange N) (i.val * N + j.val) hlt
  have hdiv : (i.val * N + j.val) / N = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * N + j.val) % N = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  change (allPairs N)[i.val * N + j.val]'(by
    rw [length_allPairs, sq]
    have hi : i.val + 1 ≤ N := i.isLt
    nlinarith [j.isLt]) = (i, j)
  unfold allPairs
  rw [hget]
  ext <;> simp [hdiv, hmod]

/-- Zero-pad an `N × M` integer matrix on the right to inner dimension `D'`. -/
def padInnerLeft {N M D' : ℕ} (X : Matrix (Fin N) (Fin M) ℤ) : Matrix (Fin N) (Fin D') ℤ :=
  fun i k => if h : k.val < M then X i ⟨k.val, h⟩ else 0

/-- Active-column entry of `padInnerLeft`. -/
theorem padInnerLeft_apply_lt {N M D' : ℕ} (X : Matrix (Fin N) (Fin M) ℤ) (i : Fin N)
    (k : Fin D') (hk : k.val < M) : padInnerLeft (D' := D') X i k = X i ⟨k.val, hk⟩ := by
  simp [padInnerLeft, hk]

/-- Padded-column entry of `padInnerLeft`. -/
theorem padInnerLeft_apply_ge {N M D' : ℕ} (X : Matrix (Fin N) (Fin M) ℤ) (i : Fin N)
    (k : Fin D') (hk : ¬k.val < M) : padInnerLeft (D' := D') X i k = 0 := by
  simp [padInnerLeft, hk]

/-- Zero-pad an `M × N` integer matrix on the bottom to inner dimension `D'`. -/
def padInnerRight {N M D' : ℕ} (Y : Matrix (Fin M) (Fin N) ℤ) : Matrix (Fin D') (Fin N) ℤ :=
  fun k j => if h : k.val < M then Y ⟨k.val, h⟩ j else 0

/-- Active-row entry of `padInnerRight`. -/
theorem padInnerRight_apply_lt {N M D' : ℕ} (Y : Matrix (Fin M) (Fin N) ℤ) (k : Fin D')
    (j : Fin N) (hk : k.val < M) : padInnerRight (D' := D') Y k j = Y ⟨k.val, hk⟩ j := by
  simp [padInnerRight, hk]

/-- Padded-row entry of `padInnerRight`. -/
theorem padInnerRight_apply_ge {N M D' : ℕ} (Y : Matrix (Fin M) (Fin N) ℤ) (k : Fin D')
    (j : Fin N) (hk : ¬k.val < M) : padInnerRight (D' := D') Y k j = 0 := by
  simp [padInnerRight, hk]

/-- Padding preserves the matrix product when `M ≤ D'`. -/
theorem padInnerLeft_mul_padInnerRight {N M D' : ℕ} (hMD : M ≤ D')
    (X : Matrix (Fin N) (Fin M) ℤ) (Y : Matrix (Fin M) (Fin N) ℤ) :
    padInnerLeft (D' := D') X * padInnerRight (D' := D') Y = X * Y := by
  ext i j
  simp only [Matrix.mul_apply, padInnerLeft, padInnerRight]
  have hite : ∀ k : Fin D',
      (if h : k.val < M then X i ⟨k.val, h⟩ else 0) *
        (if h : k.val < M then Y ⟨k.val, h⟩ j else 0) =
      if h : k.val < M then X i ⟨k.val, h⟩ * Y ⟨k.val, h⟩ j else 0 := fun k => by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if h : k < M then X i ⟨k, h⟩ * Y ⟨k, h⟩ j else 0) D']
  have hsub :
      ∑ k ∈ Finset.range D', (if h : k < M then X i ⟨k, h⟩ * Y ⟨k, h⟩ j else 0) =
        ∑ k ∈ Finset.range M, (if h : k < M then X i ⟨k, h⟩ * Y ⟨k, h⟩ j else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hMD) fun k _ hkm => ?_
    simp only [Finset.mem_range, not_lt] at hkm
    simp [Nat.not_lt.mpr hkm]
  rw [hsub, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [k.isLt]

/-- Entry magnitude bound is preserved by `padInnerLeft`. -/
theorem abs_padInnerLeft_le {N M D' : ℕ} {A : ℤ} (hA : 0 ≤ A)
    {X : Matrix (Fin N) (Fin M) ℤ} (hX : ∀ i k, |X i k| ≤ A) (i : Fin N) (k : Fin D') :
    |padInnerLeft (D' := D') X i k| ≤ A := by
  unfold padInnerLeft
  split_ifs with h
  · exact hX i ⟨k.val, h⟩
  · simpa using hA

/-- Entry magnitude bound is preserved by `padInnerRight`. -/
theorem abs_padInnerRight_le {N M D' : ℕ} {A : ℤ} (hA : 0 ≤ A)
    {Y : Matrix (Fin M) (Fin N) ℤ} (hY : ∀ k j, |Y k j| ≤ A) (k : Fin D') (j : Fin N) :
    |padInnerRight (D' := D') Y k j| ≤ A := by
  unfold padInnerRight
  split_ifs with h
  · exact hY ⟨k.val, h⟩ j
  · simpa using hA

/-! ### Exact binomial maximum-term inequality at `L = 10 * m` -/

private theorem binom_term_step_up {m k : ℕ} (hk : k < m) :
    (10 * m).choose k * 9 ^ (10 * m - k) ≤ (10 * m).choose (k + 1) * 9 ^ (10 * m - (k + 1)) := by
  have hsub : 10 * m - k = (10 * m - (k + 1)) + 1 := by omega
  rw [hsub, pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
  refine Nat.mul_le_mul_right _ ?_
  have hch := Nat.choose_succ_right_eq (10 * m) k
  have hmul : (10 * m).choose k * 9 * (k + 1) ≤ (10 * m).choose (k + 1) * (k + 1) := by
    rw [hch]
    have h9 : 9 * (k + 1) ≤ 10 * m - k := by omega
    calc (10 * m).choose k * 9 * (k + 1)
        = (10 * m).choose k * (9 * (k + 1)) := by ring
      _ ≤ (10 * m).choose k * (10 * m - k) := Nat.mul_le_mul_left _ h9
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private theorem binom_term_step_down {m k : ℕ} (hmk : m ≤ k) (hk : k < 10 * m) :
    (10 * m).choose (k + 1) * 9 ^ (10 * m - (k + 1)) ≤ (10 * m).choose k * 9 ^ (10 * m - k) := by
  have hsub : 10 * m - k = (10 * m - (k + 1)) + 1 := by omega
  rw [hsub, pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
  refine Nat.mul_le_mul_right _ ?_
  have hch := Nat.choose_succ_right_eq (10 * m) k
  have hmul : (10 * m).choose (k + 1) * (k + 1) ≤ (10 * m).choose k * 9 * (k + 1) := by
    rw [hch]
    have h9 : 10 * m - k ≤ 9 * (k + 1) := by omega
    calc (10 * m).choose k * (10 * m - k)
        ≤ (10 * m).choose k * (9 * (k + 1)) := Nat.mul_le_mul_left _ h9
      _ = (10 * m).choose k * 9 * (k + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private theorem binom_term_le_max (m k : ℕ) (hk : k ≤ 10 * m) :
    (10 * m).choose k * 9 ^ (10 * m - k) ≤ (10 * m).choose m * 9 ^ (9 * m) := by
  by_cases hkm : k ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    have hrec : ∀ t : ℕ, k + t ≤ m →
        (10 * m).choose k * 9 ^ (10 * m - k) ≤
          (10 * m).choose (k + t) * 9 ^ (10 * m - (k + t)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [← Nat.add_assoc]
        exact (ih (by omega)).trans (binom_term_step_up (by omega))
    have h := hrec d hd.symm.le
    rw [← hd, show 10 * m - m = 9 * m by omega] at h
    exact h
  · have hmk : m ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    have hrec : ∀ t : ℕ, m + t ≤ 10 * m →
        (10 * m).choose (m + t) * 9 ^ (10 * m - (m + t)) ≤
          (10 * m).choose m * 9 ^ (10 * m - m) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [← Nat.add_assoc]
        exact (binom_term_step_down (by omega) (by omega)).trans (ih (by omega))
    have h := hrec d (by omega)
    rw [← hd, show 10 * m - m = 9 * m by omega] at h
    exact h

/-- The `k = m` term is the maximum term of `(1 + 9) ^ (10 * m) = 10 ^ (10 * m)`. -/
theorem ten_pow_le_choose_mul_nine_pow (m : ℕ) :
    10 ^ (10 * m) ≤ (10 * m + 1) * K (10 * m) m * N0 (10 * m) m ^ 2 := by
  have hsum : 10 ^ (10 * m) =
      ∑ k ∈ Finset.range (10 * m + 1), (10 * m).choose k * 9 ^ (10 * m - k) := by
    have h := add_pow (1 : ℕ) 9 (10 * m)
    rw [show (1 : ℕ) + 9 = 10 by decide] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by simp [Nat.mul_comm]
  have hN0 : N0 (10 * m) m ^ 2 = 9 ^ (9 * m) := by
    unfold N0
    rw [show 10 * m - m = 9 * m by omega, ← pow_mul, mul_comm (9 * m) 2, pow_mul]
    norm_num
  rw [hsum, hN0, K, Nat.mul_assoc]
  calc ∑ k ∈ Finset.range (10 * m + 1), (10 * m).choose k * 9 ^ (10 * m - k)
      ≤ ∑ _k ∈ Finset.range (10 * m + 1), (10 * m).choose m * 9 ^ (9 * m) :=
        Finset.sum_le_sum fun k hk =>
          binom_term_le_max m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (10 * m + 1) * ((10 * m).choose m * 9 ^ (9 * m)) := by
        simp [Finset.sum_const]

/-- At `L = 10 * m`, `10 ^ (10 * m)` is bounded by `4 * (10 * m + 1) * bandSize (10 * m) m ^ 2`. -/
theorem ten_pow_le_four_mul_bandSize_sq (m : ℕ) :
    10 ^ (10 * m) ≤ 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2 := by
  have h1 := ten_pow_le_choose_mul_nine_pow m
  have h2 := K_le_four_mul_K0_sq (10 * m) m
  calc 10 ^ (10 * m)
      ≤ (10 * m + 1) * K (10 * m) m * N0 (10 * m) m ^ 2 := h1
    _ ≤ (10 * m + 1) * (4 * K0 (10 * m) m ^ 2) * N0 (10 * m) m ^ 2 := by
        gcongr
    _ = 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2 := by
        unfold bandSize
        ring

/-- At `L = 10 * m`, `bandSize (10 * m) m ≤ 10 ^ (5 * m)`. -/
theorem bandSize_le_ten_pow (m : ℕ) : bandSize (10 * m) m ≤ 10 ^ (5 * m) := by
  have hsq : bandSize (10 * m) m ^ 2 ≤ (10 ^ (5 * m)) ^ 2 := by
    have hK0 : K0 (10 * m) m ^ 2 ≤ K (10 * m) m := K0_sq_le_K (10 * m) m
    have hterm : K (10 * m) m * N0 (10 * m) m ^ 2 ≤ 10 ^ (10 * m) := by
      have hsum : 10 ^ (10 * m) =
          ∑ k ∈ Finset.range (10 * m + 1), (10 * m).choose k * 9 ^ (10 * m - k) := by
        have h := add_pow (1 : ℕ) 9 (10 * m)
        rw [show (1 : ℕ) + 9 = 10 by decide] at h
        rw [h]
        refine Finset.sum_congr rfl fun k _ => by simp [Nat.mul_comm]
      have hN0 : N0 (10 * m) m ^ 2 = 9 ^ (9 * m) := by
        unfold N0
        rw [show 10 * m - m = 9 * m by omega, ← pow_mul, mul_comm (9 * m) 2, pow_mul]
        norm_num
      rw [hsum, hN0, K]
      have hmem : m ∈ Finset.range (10 * m + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => (10 * m).choose k * 9 ^ (10 * m - k))
        (fun _ _ => Nat.zero_le _) hmem
      simpa [show 10 * m - m = 9 * m by omega] using hle
    calc bandSize (10 * m) m ^ 2
        = K0 (10 * m) m ^ 2 * N0 (10 * m) m ^ 2 := by unfold bandSize; ring
      _ ≤ K (10 * m) m * N0 (10 * m) m ^ 2 := Nat.mul_le_mul_right _ hK0
      _ ≤ 10 ^ (10 * m) := hterm
      _ = (10 ^ (5 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq

/-- For `M ^ 10 ≤ N` and `10 ^ 50 ≤ N`, setting `m = Nat.clog 4 M` satisfies `M ≤ D m` and
`10 ^ (5 * m) ≤ N`. -/
theorem ten_pow_clog_le_of_pow_ten_le {M N : ℕ} (hM : M ^ 10 ≤ N) (hN : 10 ^ 50 ≤ N) :
    M ≤ D (Nat.clog 4 M) ∧ 10 ^ (5 * Nat.clog 4 M) ≤ N := by
  refine ⟨Nat.le_pow_clog (by decide : 1 < 4) M, ?_⟩
  set m := Nat.clog 4 M
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0]
    have h1 : 1 ≤ 10 ^ 50 := Nat.one_le_pow _ _ (by decide)
    omega
  · have hlt : 4 ^ (m - 1) < M := by
      have hpred : m - 1 < Nat.clog 4 M := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp hpred
    have hpow : 10 ^ (5 * m) ≤ 10 ^ 5 * M ^ 9 := by
      have hm_eq : 5 * m = 5 + 5 * (m - 1) := by omega
      rw [hm_eq, pow_add, pow_mul]
      refine Nat.mul_le_mul_left _ ?_
      calc (10 ^ 5) ^ (m - 1) ≤ (4 ^ 9) ^ (m - 1) := Nat.pow_le_pow_left (by decide) _
        _ = (4 ^ (m - 1)) ^ 9 := by rw [← pow_mul, mul_comm 9, pow_mul]
        _ ≤ M ^ 9 := Nat.pow_le_pow_left hlt.le 9
    have hten : (10 ^ 5 * M ^ 9) ^ 10 ≤ N ^ 10 := by
      calc (10 ^ 5 * M ^ 9) ^ 10
          = 10 ^ 50 * (M ^ 10) ^ 9 := by ring
        _ ≤ N * N ^ 9 := Nat.mul_le_mul hN (Nat.pow_le_pow_left hM 9)
        _ = N ^ 10 := by ring
    exact hpow.trans (le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.zero_le _) hten)

/-! ### Dense time bound and logarithmic admission width at `L = 10 * m` -/

/-- When `10 ^ (5 * m) ≤ N`, the total instruction bound of `QueriedProduct` at `L = 10 * m`
for any query list `qs` is `O((10 * m + 1)^2 * N^2 + (10 * m + 1) * qs.length)`. -/
theorem dense_timeBound_le_general {m N : ℕ} (qs : List (Fin N × Fin N))
    (hN : 10 ^ (5 * m) ≤ N) :
    QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs + 1 ≤
      65536 * (10 * m + 1) * (60 * (10 * m + 1) * N ^ 2 + qs.length) := by
  have hm : m ≤ 10 * m := by omega
  have hband : bandSize (10 * m) m ≤ N := (bandSize_le_ten_pow m).trans hN
  have hNpos : 1 ≤ N := (Nat.one_le_pow _ _ (by decide)).trans hN
  have hpad : padN (10 * m) m N ≤ 2 * N := padN_le_two_mul (10 * m) m N hband
  have hBpos : 1 ≤ numBands (10 * m) m N := numBands_pos hm hNpos
  have h10_band : numBands (10 * m) m N ^ 2 * 10 ^ (10 * m) ≤
      16 * (10 * m + 1) * N ^ 2 := by
    have h4 := ten_pow_le_four_mul_bandSize_sq m
    calc numBands (10 * m) m N ^ 2 * 10 ^ (10 * m)
        ≤ numBands (10 * m) m N ^ 2 * (4 * (10 * m + 1) * bandSize (10 * m) m ^ 2) :=
          Nat.mul_le_mul_left _ h4
      _ = 4 * (10 * m + 1) * padN (10 * m) m N ^ 2 := by
          unfold padN
          ring
      _ ≤ 4 * (10 * m + 1) * (2 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpad 2)
      _ = 16 * (10 * m + 1) * N ^ 2 := by ring
  have h10_le : 10 ^ (10 * m) ≤ N ^ 2 := by
    calc 10 ^ (10 * m) = (10 ^ (5 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have h2_le : 2 ^ (10 * m) ≤ N ^ 2 :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans h10_le
  have hD_le : D m ≤ N := by
    calc D m = 4 ^ m := rfl
      _ ≤ 10 ^ (5 * m) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by decide) m
      _ ≤ N := hN
  have hND : N * D m ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left N hD_le
  have hB_le_N : numBands (10 * m) m N ≤ 2 * N := by
    have hbpos : 1 ≤ bandSize (10 * m) m := bandSize_pos hm
    calc numBands (10 * m) m N
        ≤ numBands (10 * m) m N * bandSize (10 * m) m := Nat.le_mul_of_pos_right _ hbpos
      _ = padN (10 * m) m N := rfl
      _ ≤ 2 * N := hpad
  have hBsq : numBands (10 * m) m N ^ 2 ≤ 4 * N ^ 2 := by
    calc numBands (10 * m) m N ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hB_le_N 2
      _ = 4 * N ^ 2 := by ring
  have hB1 : (numBands (10 * m) m N + 1) * 10 ^ (10 * m) ≤ 32 * (10 * m + 1) * N ^ 2 := by
    have hle : numBands (10 * m) m N + 1 ≤ 2 * numBands (10 * m) m N ^ 2 := by
      have : numBands (10 * m) m N ≤ numBands (10 * m) m N ^ 2 := Nat.le_self_pow (by decide) _
      omega
    calc (numBands (10 * m) m N + 1) * 10 ^ (10 * m)
        ≤ 2 * numBands (10 * m) m N ^ 2 * 10 ^ (10 * m) := Nat.mul_le_mul_right _ hle
      _ = 2 * (numBands (10 * m) m N ^ 2 * 10 ^ (10 * m)) := by ring
      _ ≤ 2 * (16 * (10 * m + 1) * N ^ 2) := Nat.mul_le_mul_left 2 h10_band
      _ = 32 * (10 * m + 1) * N ^ 2 := by ring
  have hleaves : ∑ T ∈ tiles (10 * m) m N,
      (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card ≤
        16 * (10 * m + 1) * N ^ 2 := by
    calc ∑ T ∈ tiles (10 * m) m N,
          (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card
        ≤ ∑ _T ∈ tiles (10 * m) m N, 10 ^ (10 * m) := by
          refine Finset.sum_le_sum fun T _ => ?_
          calc (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card
              ≤ Fintype.card (Leaf (10 * m)) := Finset.card_le_univ _
            _ = 10 ^ (10 * m) := card_vertex (10 * m)
      _ = (tiles (10 * m) m N).card * 10 ^ (10 * m) := by simp [Finset.sum_const]
      _ = numBands (10 * m) m N ^ 2 * 10 ^ (10 * m) := by rw [card_tiles]
      _ ≤ 16 * (10 * m + 1) * N ^ 2 := h10_band
  have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hNpos
  have hN2_le : N ^ 2 ≤ (10 * m + 1) * N ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine (QueriedProduct.timeBound_le hm qs).trans ?_
  refine Nat.mul_le_mul_left _ ?_
  nlinarith only [h1N2, hND, h2_le, hB1, hBsq, hleaves, hN2_le]

/-- On all `N^2` coordinate pairs (`allPairs N`), `QueriedProduct.timeBound` at `L = 10 * m` is
at most `4000000 * (10 * Nat.log 2 N + 1)^2 * N^2`. -/
theorem dense_timeBound_allPairs_le {m N : ℕ} (hN : 10 ^ (5 * m) ≤ N) :
    QueriedProduct.timeBound (show m ≤ 10 * m by omega) (allPairs N) + 1 ≤
      4000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 := by
  have hm_log : m ≤ Nat.log 2 N := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact Nat.zero_le _
    · have h2m : 2 ^ m ≤ N := by
        calc 2 ^ m ≤ (10 ^ 5) ^ m := Nat.pow_le_pow_left (by decide) m
          _ = 10 ^ (5 * m) := by rw [← pow_mul]
          _ ≤ N := hN
      have hNpos : N ≠ 0 := by
        have := Nat.one_le_pow (5 * m) 10 (by decide)
        omega
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hNpos).mpr h2m
  have hgen := dense_timeBound_le_general (allPairs N) hN
  rw [length_allPairs] at hgen
  have hmul : 10 * m + 1 ≤ 10 * Nat.log 2 N + 1 := by omega
  have hsq : (10 * m + 1) ^ 2 ≤ (10 * Nat.log 2 N + 1) ^ 2 := Nat.pow_le_pow_left hmul 2
  have h1 : 1 ≤ 10 * m + 1 := Nat.succ_pos _
  have hsum : 60 * (10 * m + 1) * N ^ 2 + N ^ 2 ≤ 61 * (10 * m + 1) * N ^ 2 := by
    nlinarith only [h1, Nat.zero_le (N ^ 2)]
  calc QueriedProduct.timeBound (show m ≤ 10 * m by omega) (allPairs N) + 1
      ≤ 65536 * (10 * m + 1) * (60 * (10 * m + 1) * N ^ 2 + N ^ 2) := hgen
    _ ≤ 65536 * (10 * m + 1) * (61 * (10 * m + 1) * N ^ 2) := Nat.mul_le_mul_left _ hsum
    _ = 3997696 * (10 * m + 1) ^ 2 * N ^ 2 := by ring
    _ ≤ 4000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 := by
        nlinarith only [hsq, Nat.zero_le (N ^ 2)]

/-- Polynomial magnitude, word-budget, and memory-end envelopes at `L = 10 * m` when
`10 ^ (5 * m) ≤ N`. -/
theorem dense_envelopes {m N Q A : ℕ} (hN : 10 ^ (5 * m) ≤ N) :
    QueriedProduct.magnitudeBound (10 * m) A + QueriedProduct.wordBudget (10 * m) m N Q + 1 ≤
        2 ^ 40 * (N + Q + A + 2) ^ 10 ∧
      QueriedProduct.memoryEnd (10 * m) m N Q ≤ 128 * (N + Q + A + 2) ^ 4 := by
  let S := N + Q + A + 2
  let Z := S ^ 2
  have hs : 2 ≤ S := by dsimp only [S]; omega
  have hz : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hsz : S ≤ Z := Nat.le_self_pow (by decide) _
  have hNN : N ≤ S := by dsimp only [S]; omega
  have hN0 : N ≤ Z := hNN.trans hsz
  have hQ0 : Q ≤ Z := (show Q ≤ S by dsimp only [S]; omega).trans hsz
  have hA0 : A ≤ Z := (show A ≤ S by dsimp only [S]; omega).trans hsz
  have h10 : 10 ^ (10 * m) ≤ Z := by
    calc 10 ^ (10 * m) = (10 ^ (5 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ S ^ 2 := Nat.pow_le_pow_left hNN 2
  have h2 : 2 ^ (10 * m) ≤ Z := (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans h10
  have h7 : 7 ^ (10 * m) ≤ Z := (Nat.pow_le_pow_left (by decide : 7 ≤ 10) _).trans h10
  have hL : 10 * m ≤ Z := (Nat.lt_pow_self (by decide : 1 < 10)).le.trans h10
  have hD : D m ≤ Z := by
    have hDm : D m ≤ N := by
      calc D m = 4 ^ m := rfl
        _ ≤ (10 ^ 5) ^ m := Nat.pow_le_pow_left (by decide) m
        _ = 10 ^ (5 * m) := by rw [← pow_mul]
        _ ≤ N := hN
    exact hDm.trans hN0
  have hbandpos : 0 < bandSize (10 * m) m := bandSize_pos (by omega)
  have hB : numBands (10 * m) m N ≤ Z := by
    have hB_le_N : numBands (10 * m) m N ≤ N := by
      unfold numBands
      generalize bandSize (10 * m) m = B at hbandpos ⊢
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hbandpos).mpr ?_)
      have hNmul : N ≤ N * B := Nat.le_mul_of_pos_right N hbandpos
      rw [Nat.succ_mul]
      omega
    exact hB_le_N.trans hN0
  have hall : PrunedQuery.epochAllowance (10 * m) ≤ 2 * Z := by
    unfold PrunedQuery.epochAllowance
    omega
  have hz1 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hz
  have hz2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have hz23 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hz (by decide)
  have hz35 : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hz (by decide)
  have hZ1 : (Z + 1) * Z = Z ^ 2 + Z := by rw [Nat.add_mul, Nat.one_mul, ← sq]
  have hii : QueriedProduct.inputEnd m N Q ≤ 9 * Z ^ 2 := by
    calc QueriedProduct.inputEnd m N Q ≤ 5 + 2 * (Z * Z) + 2 * Z := by
          dsimp only [QueriedProduct.inputEnd]; gcongr
      _ ≤ 9 * Z ^ 2 := by rw [← sq]; omega
  have hbe : BandPreparation.memoryEnd (10 * m) m N ≤ 21 * Z ^ 2 := by
    calc BandPreparation.memoryEnd (10 * m) m N
        ≤ ((4 + 2 * (Z * Z) + (2 + Z + Z) + Z) + (4 + 2 * (Z * Z)) + Z + Z) + 2 * Z * Z := by
          simp only [BandPreparation.memoryEnd, BandPreparation.catalogueBase,
            BandPreparation.tableBase, BandPreparation.inverseBase, BandPreparation.snapshotBase,
            BandPreparation.inputEnd, Encoding.scratchBase, Encoding.outputBase]
          gcongr
      _ ≤ 21 * Z ^ 2 := by rw [mul_assoc 2 Z Z, ← sq]; omega
  have hwe : Wanted.memoryLimit (10 * m) m N Q ≤ 15 * Z ^ 2 := by
    calc Wanted.memoryLimit (10 * m) m N Q ≤ 6 + 4 * Z + 2 * Z + 3 * Z ^ 2 := by
          rw [Wanted.memoryLimit_eq]; gcongr
      _ ≤ 15 * Z ^ 2 := by omega
  have hcc : QueriedProduct.codeBase (10 * m) m N Q ≤ 56 * Z ^ 2 := by
    calc QueriedProduct.codeBase (10 * m) m N Q
        ≤ (21 * Z ^ 2 + 15 * Z ^ 2 + 9 * Z ^ 2) + 9 * Z ^ 2 + Z ^ 2 + 1 := by
          dsimp only [QueriedProduct.codeBase, QueriedProduct.offsetBase,
            QueriedProduct.snapshotBase]
          gcongr
      _ ≤ 56 * Z ^ 2 := by omega
  have hou : QueriedProduct.outputBase (10 * m) m N Q ≤ 59 * Z ^ 2 := by
    calc QueriedProduct.outputBase (10 * m) m N Q ≤ 56 * Z ^ 2 + Z + Z + Z := by
          dsimp only [QueriedProduct.outputBase, QueriedProduct.groupedBase,
            QueriedProduct.originalBase]
          gcongr
      _ ≤ 59 * Z ^ 2 := by omega
  have hff : QueriedProduct.scratchBase (10 * m) m N Q ≤ 60 * Z ^ 2 := by
    calc QueriedProduct.scratchBase (10 * m) m N Q ≤ 59 * Z ^ 2 + Z := by
          dsimp only [QueriedProduct.scratchBase]; gcongr
      _ ≤ 60 * Z ^ 2 := by omega
  have hee : QueriedProduct.memoryEnd (10 * m) m N Q ≤ 128 * Z ^ 2 := by
    calc QueriedProduct.memoryEnd (10 * m) m N Q
        ≤ 60 * Z ^ 2 + 4 * (Z + 1) + 2 * (Z + 1) * Z + Z := by
          dsimp only [QueriedProduct.memoryEnd, QueriedProduct.stampBase]; gcongr
      _ ≤ 128 * Z ^ 2 := by rw [Nat.mul_assoc 2, hZ1]; omega
  have hep : QueriedProduct.epochBound (10 * m) m N ≤ 3 * Z ^ 3 := by
    calc QueriedProduct.epochBound (10 * m) m N ≤ Z ^ 2 * (1 + 2 * Z) := by
          dsimp only [QueriedProduct.epochBound]; gcongr
      _ = Z ^ 2 + 2 * Z ^ 3 := by ring
      _ ≤ 3 * Z ^ 3 := by omega
  have hbb : BandPreparation.wordBudget (10 * m) m N ≤ 2048 * Z ^ 2 := by
    calc BandPreparation.wordBudget (10 * m) m N
        ≤ 256 * (Z + Z + Z * Z + Z + Z + 2 * Z * Z + 1) := by
          dsimp only [BandPreparation.wordBudget]; gcongr
      _ ≤ 2048 * Z ^ 2 := by rw [mul_assoc 2 Z Z, ← sq]; omega
  have hwb : Wanted.wordBudget (10 * m) m N Q ≤ 2 ^ 20 * Z ^ 2 := by
    have hrb : Wanted.routeBudget (10 * m) m N (Wanted.tableAddress (10 * m) Q) ≤ 1024 * Z ^ 2 := by
      calc Wanted.routeBudget (10 * m) m N (Wanted.tableAddress (10 * m) Q)
          ≤ 64 * (Z + Z + (Z * 2 + 5 + Z) + Z ^ 2 + Z + Z + 1) := by
            dsimp only [Wanted.routeBudget, Wanted.tableAddress, Wanted.inputLimit]; gcongr
        _ ≤ 1024 * Z ^ 2 := by omega
    calc Wanted.wordBudget (10 * m) m N Q
        ≤ 256 * (2048 * Z ^ 2 + 1024 * Z ^ 2 + 15 * Z ^ 2 + Z + Z + Z + Z ^ 2 + Z + Z + 16) := by
          dsimp only [Wanted.wordBudget]; gcongr
      _ ≤ 2 ^ 20 * Z ^ 2 := by omega
  have hkb : PrunedQuery.kernelBudget (10 * m) (QueriedProduct.scratchBase (10 * m) m N Q)
      (BandPreparation.memoryEnd (10 * m) m N) (BandPreparation.memoryEnd (10 * m) m N)
      (QueriedProduct.codeBase (10 * m) m N Q) (QueriedProduct.outputBase (10 * m) m N Q) Q
      (QueriedProduct.epochBound (10 * m) m N) ≤ 4096 * Z ^ 3 := by
    calc PrunedQuery.kernelBudget (10 * m) (QueriedProduct.scratchBase (10 * m) m N Q)
          (BandPreparation.memoryEnd (10 * m) m N) (BandPreparation.memoryEnd (10 * m) m N)
          (QueriedProduct.codeBase (10 * m) m N Q) (QueriedProduct.outputBase (10 * m) m N Q) Q
          (QueriedProduct.epochBound (10 * m) m N)
        ≤ (256 * (Z + 1) * Z + 32 * Z + 512) +
            ((8 * (60 * Z ^ 2) + 64 * (Z + 1) * Z + 21 * Z ^ 2 + 21 * Z ^ 2 + 2 * Z +
              (3 * Z ^ 3 + 1) + 2 * Z + 128) + 4 * (56 * Z ^ 2 + 59 * Z ^ 2 + Z + 1)) := by
          dsimp only [PrunedQuery.kernelBudget, PrunedQuery.addressBound,
            PrunedQuery.evaluationBudget, PrunedQuery.nodeBudget]
          gcongr
      _ ≤ 4096 * Z ^ 3 := by rw [Nat.mul_assoc 256, Nat.mul_assoc 64, hZ1]; omega
  have hab : QueriedProduct.wordBudget (10 * m) m N Q ≤ 2 ^ 32 * Z ^ 3 := by
    calc QueriedProduct.wordBudget (10 * m) m N Q
        ≤ 1024 * (2048 * Z ^ 2 + 2 ^ 20 * Z ^ 2 + 4096 * Z ^ 3 + 128 * Z ^ 2 +
            9 * Z ^ 2 + Z + Z + Z + 16) := by
          dsimp only [QueriedProduct.wordBudget]; gcongr
      _ ≤ 2 ^ 32 * Z ^ 3 := by omega
  have hmg : QueriedProduct.magnitudeBound (10 * m) A ≤ 4 * Z ^ 5 := by
    calc QueriedProduct.magnitudeBound (10 * m) A
        ≤ Z * Z + Z * Z + Z * ((Z * Z) * (Z * Z)) + Z := by
          dsimp only [QueriedProduct.magnitudeBound, PrunedQuery.magnitudeBound]; gcongr
      _ ≤ 4 * Z ^ 5 := by ring_nf; omega
  have h1 : QueriedProduct.magnitudeBound (10 * m) A + QueriedProduct.wordBudget (10 * m) m N Q + 1
      ≤ 2 ^ 40 * Z ^ 5 := by omega
  simpa only [Z, S, ← pow_mul, Nat.reduceMul] using And.intro h1 hee

/-- Logarithmic physical word width suffices for dense `L = 10 * m` queried products. -/
theorem dense_admissionWidth_le {m N Q A : ℕ} (hN : 10 ^ (5 * m) ≤ N) :
    QueriedProduct.admissionWidth (10 * m) m N Q A ≤ 128 * Nat.clog 2 (N + Q + A + 2) := by
  let S := N + Q + A + 2
  have hs : 1 < S := by dsimp only [S]; omega
  have hl := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hs
  have hp := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) S
  have he := (dense_envelopes (Q := Q) (A := A) hN).1
  have hpow : QueriedProduct.magnitudeBound (10 * m) A +
      QueriedProduct.wordBudget (10 * m) m N Q + 1 ≤ 2 ^ (40 + 10 * Nat.clog 2 S) := by
    calc _ ≤ 2 ^ 40 * S ^ 10 := he
      _ ≤ 2 ^ 40 * (2 ^ Nat.clog 2 S) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 10)
      _ = _ := by rw [pow_add, ← pow_mul, Nat.mul_comm (Nat.clog 2 S) 10]
  have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr hpow
  unfold QueriedProduct.admissionWidth
  dsimp only [S] at hc hl
  omega

/-- **Dense thin rectangular matrix multiplication on the Word RAM**: given `X : Fin N → Fin M → ℤ`
and `Y : Fin M → Fin N → ℤ` with `M ^ 10 ≤ N`, `10 ^ 50 ≤ N`, and entry bound `A`, the fixed
160-register standard-basis Word-RAM program `(QueriedProduct.program false).program Reg.output`
computes all `N^2` entries of `X * Y` in at most `4000000 * (10 * Nat.log 2 N + 1)^2 * N^2`
instructions at every physical word width `W ≥ 128 * Nat.clog 2 (N + N^2 + A + 2)`. -/
theorem dense_rect_matmul_runs {W N M A : ℕ}
    (X : Matrix (Fin N) (Fin M) ℤ) (Y : Matrix (Fin M) (Fin N) ℤ)
    (hM : M ^ 10 ≤ N) (hN : 10 ^ 50 ≤ N)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hW : 128 * Nat.clog 2 (N + N ^ 2 + A + 2) ≤ W) :
    let m := Nat.clog 4 M
    let X' := padInnerLeft (D' := D m) X
    let Y' := padInnerRight (D' := D m) Y
    let qs := allPairs N
    InputFits W (QueriedProduct.input false (10 * m) X' Y' qs) ∧
    ∃ y n,
      Runs W ((QueriedProduct.program false).program QueriedProduct.Reg.output)
        (State.init (QueriedProduct.input false (10 * m) X' Y' qs))
        ⟨(QueriedProduct.program false).size, y⟩ n ∧
      Executes W ((QueriedProduct.program false).program QueriedProduct.Reg.output)
        (State.init (QueriedProduct.input false (10 * m) X' Y' qs))
        (QueriedProduct.outputBase (10 * m) m N qs.length) (n + 1) ∧
      n + 1 ≤ 4000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 ∧
      y.Bounded W ∧
      (∀ i j : Fin N,
        y.mem (QueriedProduct.outputBase (10 * m) m N qs.length + (i.val * N + j.val)) =
          Signed.encode ((X * Y) i j)) := by
  intro m X' Y' qs
  obtain ⟨hMD, h10⟩ := ten_pow_clog_le_of_pow_ten_le hM hN
  have hW' : QueriedProduct.admissionWidth (10 * m) m N qs.length A ≤ W := by
    rw [show qs.length = N ^ 2 from length_allPairs N]
    exact (dense_admissionWidth_le h10).trans hW
  have hA0 : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg A
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, _⟩ :=
    QueriedProduct.runs_wide (show m ≤ 10 * m by omega) false X' Y' qs
      (abs_padInnerLeft_le hA0 hX) (abs_padInnerRight_le hA0 hY)
      (fun h => Bool.noConfusion h) hW'
  refine ⟨hi, y, n, hr, he,
    (Nat.add_le_add_right hn 1).trans (dense_timeBound_allPairs_le h10), hy, fun i j => ?_⟩
  let idx : Fin qs.length := ⟨i.val * N + j.val, by
    rw [show qs.length = N ^ 2 from length_allPairs N, sq]
    have hi' : i.val + 1 ≤ N := i.isLt
    nlinarith [j.isLt]⟩
  have hval := hv idx
  have hget : qs.get idx = (i, j) := get_allPairs N i j
  rw [hget] at hval
  simpa only [X', Y', padInnerLeft_mul_padInnerRight hMD X Y] using hval

end Papers.arxiv_2410_22477

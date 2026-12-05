module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small-`n` Computable Verification for the Partition Asymptotic Bound (`1 ≤ n ≤ 36`)

This module implements a computable pentagonal-number dynamic program matching `Nat.Partition`
cardinalities and interval-rational Taylor bounds for `Real.exp` and `Real.sqrt` to certify the
uniform Rademacher error bound for `1 ≤ n ≤ 36`.

## Main declarations

* `Papers.arxiv_2402_07115.abs_leading_sub_rademacherLead_le_of_le_thirtySix`:
  verified uniform error bound for `1 ≤ n ≤ 36`.

## Source correspondence

* `main.tex` (`arXiv:2402.07115`):
  - `\label{lemma3}` (lines 230--234): numerical verification for small `n` (`1 ≤ n ≤ 36`).

## Formalization Notes

None.
-/

public section

open Finset Real

namespace Papers.arxiv_2402_07115


private def pentagonalPos (k : ℕ) : ℕ := k * (3 * k - 1) / 2
private def pentagonalNeg (k : ℕ) : ℕ := k * (3 * k + 1) / 2

private lemma pentagonalPos_eq (k : ℕ) : pentagonalPos k = pentagonal (k : ℤ) := by
  have h1 := two_mul_natCast_pentagonal (k : ℤ)
  rcases k with _ | k
  · simp [pentagonalPos, pentagonal_def]
  · have hdvd : 2 ∣ (k + 1) * (3 * (k + 1) - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact dvd_mul_of_dvd_right ⟨3 * t + 1, by omega⟩ _
      · exact dvd_mul_of_dvd_left ⟨t + 1, by omega⟩ _
    have hnat : 2 * pentagonalPos (k + 1) = (k + 1) * (3 * (k + 1) - 1) := by
      rw [pentagonalPos, Nat.mul_div_cancel' hdvd]
    have hcast : (2 : ℤ) * (pentagonalPos (k + 1) : ℤ) =
        ((k + 1 : ℕ) : ℤ) * (3 * ((k + 1 : ℕ) : ℤ) - 1) := by
      have hc := congrArg (Nat.cast : ℕ → ℤ) hnat
      have hsub : 1 ≤ 3 * (k + 1) := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at hc
      push_cast at hc ⊢
      exact hc
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (hcast.trans h1.symm)

private lemma pentagonalNeg_eq (k : ℕ) : pentagonalNeg k = pentagonal (-(k : ℤ)) := by
  have h1 := two_mul_natCast_pentagonal (-(k : ℤ))
  have hdvd : 2 ∣ k * (3 * k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨3 * t + 2, by omega⟩ _
  rcases hdvd with ⟨q, hq⟩
  have hq' : pentagonalNeg k = q := by rw [pentagonalNeg, hq, Nat.mul_div_cancel_left _ two_pos]
  have h2q : (2 : ℤ) * (pentagonalNeg k : ℤ) = (-(k : ℤ)) * (3 * (-(k : ℤ)) - 1) := by
    rw [hq']
    linarith [show (2 : ℤ) * (q : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) by exact_mod_cast hq.symm]
  omega

private def pentagonalStep (n : ℕ) (prev : List ℤ) : ℤ :=
  ((List.range n).map fun i ↦
    let g1 := pentagonalPos (i + 1)
    let g2 := pentagonalNeg (i + 1)
    let sgn : ℤ := if i % 2 = 0 then 1 else -1
    (if g1 ≤ n then sgn * prev.getD (n - g1) 0 else 0) +
      (if g2 ≤ n then sgn * prev.getD (n - g2) 0 else 0)).sum

private def pentagonalList : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
    let prev := pentagonalList n
    prev ++ [pentagonalStep (n + 1) prev]

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma negOnePow_eq_ite_mod (i : ℕ) :
    Int.negOnePow (i : ℤ) = if i % 2 = 0 then (1 : ℤ) else -1 := by
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp only [show (t + t) % 2 = 0 by omega, ↓reduceIte,
      show ((t + t : ℕ) : ℤ) = 2 * (t : ℤ) by push_cast; ring, Int.negOnePow_two_mul,
      Units.val_one]
  · simp only [show ¬ (2 * t + 1) % 2 = 0 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one,
      one_mul, Units.val_neg, Units.val_one]

private lemma pentagonalStep_eq_sum (n : ℕ) (prev : List ℤ) :
    pentagonalStep n prev =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * prev.getD (n - pentagonal k) 0 := by
  let f : ℤ → ℤ := fun k ↦
    if pentagonal k ≤ n then Int.negOnePow (k - 1) * prev.getD (n - pentagonal k) 0 else 0
  have h1 : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
      Int.negOnePow (k - 1) * prev.getD (n - pentagonal k) 0) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0), f k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; split_ifs <;> simp_all
  have hpart : (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0) =
      (Finset.range n).image (fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ)) ∪
        (Finset.range n).image (fun i : ℕ ↦ -((i + 1 : ℕ) : ℤ)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨_, _⟩, hne⟩
      rcases lt_or_gt_of_ne hne with _ | _
      · exact Or.inr ⟨(-k - 1).toNat, by omega, by omega⟩
      · exact Or.inl ⟨(k - 1).toNat, by omega, by omega⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range n).image (fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ)))
      ((Finset.range n).image (fun i : ℕ ↦ -((i + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_image] at hk1 hk2
    obtain ⟨_, _, rfl⟩ := hk1; obtain ⟨_, _, _⟩ := hk2; omega
  rw [h1, hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    ← Finset.sum_add_distrib, pentagonalStep, list_range_map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  have hp1 : pentagonalPos (i + 1) = pentagonal ((i + 1 : ℕ) : ℤ) := pentagonalPos_eq (i + 1)
  have hp2 : pentagonalNeg (i + 1) = pentagonal (-((i + 1 : ℕ) : ℤ)) := pentagonalNeg_eq (i + 1)
  have hpos_sgn : Int.negOnePow (((i + 1 : ℕ) : ℤ) - 1) = if i % 2 = 0 then (1 : ℤ) else -1 := by
    rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by push_cast; ring, negOnePow_eq_ite_mod]
  have hneg_sgn : Int.negOnePow (-((i + 1 : ℕ) : ℤ) - 1) =
      if i % 2 = 0 then (1 : ℤ) else -1 := by
    rw [show -((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) + 2 * (-((i + 1 : ℕ) : ℤ)) by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, negOnePow_eq_ite_mod]
  rw [hp1, hp2, hpos_sgn, hneg_sgn]

private lemma pentagonalList_spec (N : ℕ) :
    (pentagonalList N).length = N + 1 ∧
      ∀ i ≤ N, (pentagonalList N).getD i 0 = (Fintype.card (Nat.Partition i) : ℤ) := by
  induction N with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [pentagonalList]
  | succ N ih =>
    rcases ih with ⟨hlen, hget⟩
    refine ⟨by simp [pentagonalList, hlen], fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hiN : i ≤ N := Nat.lt_succ_iff.mp hlt
      have hi_len : i < (pentagonalList N).length := by omega
      simp only [pentagonalList, List.getD_eq_getElem?_getD, List.getElem?_append_left hi_len]
      simpa [List.getD_eq_getElem?_getD] using hget i hiN
    · have helem : (pentagonalList (N + 1)).getD (N + 1) 0 =
          pentagonalStep (N + 1) (pentagonalList N) := by
        simp [pentagonalList, List.getD_eq_getElem?_getD, hlen]
      rw [helem, pentagonalStep_eq_sum, Nat.Partition.card_partition_eq_sum_pentagonal (by omega)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_filter.mp hk
      have hpent_pos : 1 ≤ pentagonal k := by
        by_contra h0
        have hp0 : pentagonal k = 0 := by omega
        exact hk'.2.1 (pentagonal_injective (by simpa [pentagonal_def] using hp0))
      rw [hget (N + 1 - pentagonal k) (by omega)]

private def sqrtBoundsGo (val : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then (lo, hi)
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ val then sqrtBoundsGo val fuel mid hi
      else sqrtBoundsGo val fuel lo mid

private def sqrtBounds (val : ℕ) : ℕ × ℕ :=
  let hi := if val < 524288 * 524288 then 524288 else val + 1
  sqrtBoundsGo val 20 0 hi

private lemma sqrtBoundsGo_spec (val fuel lo hi : ℕ) (hlo : lo * lo ≤ val) (hhi : val ≤ hi * hi) :
    (sqrtBoundsGo val fuel lo hi).1 * (sqrtBoundsGo val fuel lo hi).1 ≤ val ∧
      val ≤ (sqrtBoundsGo val fuel lo hi).2 * (sqrtBoundsGo val fuel lo hi).2 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    dsimp only [sqrtBoundsGo]
    split_ifs with hstop hmid
    · exact ⟨hlo, hhi⟩
    · exact ih _ _ hmid hhi
    · exact ih _ _ hlo (by omega)

private lemma sqrtBounds_spec (val : ℕ) :
    (sqrtBounds val).1 ^ 2 ≤ val ∧ val ≤ (sqrtBounds val).2 ^ 2 := by
  have h0 : 0 * 0 ≤ val := Nat.zero_le _
  have hhi : val ≤ (if val < 524288 * 524288 then 524288 else val + 1) *
      (if val < 524288 * 524288 then 524288 else val + 1) := by
    split_ifs with h
    · exact h.le
    · nlinarith
  simpa only [sqrtBounds, sq] using sqrtBoundsGo_spec val 20 0 _ h0 hhi

private noncomputable def qToReal (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

private def qMul (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1, x.2 * y.2)
private def qAdd (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
private def qFloor (p : ℕ × ℕ) : ℕ × ℕ := (p.1 * 1000000 / p.2, 1000000)
private def qCeil (p : ℕ × ℕ) : ℕ × ℕ := ((p.1 * 1000000 + p.2 - 1) / p.2, 1000000)
private def qLe (x y : ℕ × ℕ) : Bool := decide (x.1 * y.2 ≤ y.1 * x.2)
private def qSubLe (x y z : ℕ × ℕ) : Bool :=
  decide (x.1 * y.2 * z.2 ≤ y.1 * x.2 * z.2 + z.1 * x.2 * y.2)

private lemma qToReal_nonneg (x : ℕ × ℕ) : 0 ≤ qToReal x := by rw [qToReal]; positivity

private lemma qToReal_mul (x y : ℕ × ℕ) : qToReal (qMul x y) = qToReal x * qToReal y := by
  simp only [qToReal, qMul, Nat.cast_mul]; ring

private lemma qToReal_add {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    qToReal (qAdd x y) = qToReal x + qToReal y := by
  simp only [qToReal, qAdd, Nat.cast_add, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hx.ne', Nat.cast_ne_zero.mpr hy.ne']

private lemma qFloor_le {p : ℕ × ℕ} (hp : 0 < p.2) : qToReal (qFloor p) ≤ qToReal p := by
  have hmulR : ((p.1 * 1000000 / p.2 : ℕ) : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) * 1000000 := by
    exact_mod_cast Nat.div_mul_le_self (p.1 * 1000000) p.2
  rw [qToReal, qFloor, qToReal, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hp)]
  exact hmulR

private lemma le_qCeil {p : ℕ × ℕ} (hp : 0 < p.2) : qToReal p ≤ qToReal (qCeil p) := by
  have hdm := Nat.div_add_mod (p.1 * 1000000 + p.2 - 1) p.2
  have hmod := Nat.mod_lt (p.1 * 1000000 + p.2 - 1) hp
  rw [mul_comm p.2] at hdm
  have hmulR : (p.1 : ℝ) * 1000000 ≤
      (((p.1 * 1000000 + p.2 - 1) / p.2 : ℕ) : ℝ) * (p.2 : ℝ) := by
    exact_mod_cast (by omega : p.1 * 1000000 ≤ ((p.1 * 1000000 + p.2 - 1) / p.2) * p.2)
  rw [qToReal, qCeil, qToReal, Nat.cast_ofNat, div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num)]
  exact hmulR

private lemma qLe_iff {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    qLe x y = true ↔ qToReal x ≤ qToReal y := by
  rw [qLe, decide_eq_true_eq, qToReal, qToReal,
    div_le_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)]
  exact_mod_cast Iff.rfl

private lemma qSubLe_iff {x y z : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) (hz : 0 < z.2) :
    qSubLe x y z = true ↔ qToReal x - qToReal y ≤ qToReal z := by
  have hxR : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr hx
  have hyR : (0 : ℝ) < (y.2 : ℝ) := Nat.cast_pos.mpr hy
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  rw [qSubLe, decide_eq_true_eq, qToReal, qToReal, qToReal, sub_le_iff_le_add,
    ← mul_le_mul_iff_left₀ (mul_pos hxR (mul_pos hyR hzR))]
  have heq : (x.1 : ℝ) / (x.2 : ℝ) * ((x.2 : ℝ) * ((y.2 : ℝ) * (z.2 : ℝ))) =
      (x.1 : ℝ) * (y.2 : ℝ) * (z.2 : ℝ) := by field_simp [hxR.ne']
  have heq2 : ((z.1 : ℝ) / (z.2 : ℝ) + (y.1 : ℝ) / (y.2 : ℝ)) *
      ((x.2 : ℝ) * ((y.2 : ℝ) * (z.2 : ℝ))) =
      (y.1 : ℝ) * (x.2 : ℝ) * (z.2 : ℝ) + (z.1 : ℝ) * (x.2 : ℝ) * (y.2 : ℝ) := by
    field_simp [hyR.ne', hzR.ne']; ring
  rw [heq, heq2]; exact_mod_cast Iff.rfl

private def expTaylor8Q (y : ℕ × ℕ) : ℕ × ℕ :=
  let num := ((List.range 9).map fun m ↦
    (Nat.factorial 8 / Nat.factorial m) * y.1 ^ m * y.2 ^ (8 - m)).sum
  (num, 40320 * y.2 ^ 8)

private def expTaylor8HiQ (y : ℕ × ℕ) : ℕ × ℕ :=
  qAdd (expTaylor8Q y) (y.1 ^ 9 * 10, y.2 ^ 9 * 3265920)

private def sqDown (x : ℕ × ℕ) : ℕ × ℕ := qFloor (qMul x x)
private def sqUp (x : ℕ × ℕ) : ℕ × ℕ := qCeil (qMul x x)

private def expLoQ (x : ℕ × ℕ) : ℕ × ℕ :=
  let y := qFloor (x.1, x.2 * 16)
  sqDown (sqDown (sqDown (sqDown (qFloor (expTaylor8Q y)))))

private def expHiQ (x : ℕ × ℕ) : ℕ × ℕ :=
  let y := qCeil (x.1, x.2 * 16)
  sqUp (sqUp (sqUp (sqUp (qCeil (expTaylor8HiQ y)))))

private lemma expLoQ_den_pos (x : ℕ × ℕ) : 0 < (expLoQ x).2 := by
  rw [expLoQ, sqDown, qFloor]; norm_num

private lemma expHiQ_den_pos (x : ℕ × ℕ) : 0 < (expHiQ x).2 := by
  rw [expHiQ, sqUp, qCeil]; norm_num

private lemma expTaylor8Q_eq {y : ℕ × ℕ} (hy : 0 < y.2) :
    qToReal (expTaylor8Q y) = ∑ m ∈ Finset.range 9, (qToReal y) ^ m / (Nat.factorial m : ℝ) := by
  have hyR : (y.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  rw [qToReal, expTaylor8Q, list_range_map_sum]; dsimp only
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm8 : m ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hfac : ((Nat.factorial 8 / Nat.factorial m : ℕ) : ℝ) * (Nat.factorial m : ℝ) =
      (40320 : ℝ) := by
    have hnat : (Nat.factorial 8 / Nat.factorial m) * Nat.factorial m = Nat.factorial 8 :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hm8)
    exact_mod_cast hnat.trans (by decide : Nat.factorial 8 = 40320)
  have hpow : (y.2 : ℝ) ^ (8 - m) * (y.2 : ℝ) ^ m = (y.2 : ℝ) ^ 8 := by
    rw [← pow_add, Nat.sub_add_cancel hm8]
  rw [qToReal, div_pow]; push_cast
  have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hyR, hmf]
  have hmul : ((Nat.factorial 8 / Nat.factorial m : ℕ) : ℝ) * (Nat.factorial m : ℝ) *
      ((y.2 : ℝ) ^ (8 - m) * (y.2 : ℝ) ^ m) = (40320 : ℝ) * (y.2 : ℝ) ^ 8 := by
    rw [hfac, hpow]
  linear_combination (y.1 : ℝ) ^ m * hmul

private lemma expLoQ_le_exp {x : ℕ × ℕ} (hx : 0 < x.2) :
    qToReal (expLoQ x) ≤ Real.exp (qToReal x) := by
  set y := qFloor (x.1, x.2 * 16)
  have hy2 : 0 < y.2 := by dsimp [y, qFloor]; omega
  have hy_le : qToReal y ≤ qToReal x / 16 :=
    (qFloor_le (p := (x.1, x.2 * 16)) (by positivity)).trans_eq
      (by simp only [qToReal, Nat.cast_mul, Nat.cast_ofNat]; ring)
  have ht_le : qToReal (expTaylor8Q y) ≤ Real.exp (qToReal y) := by
    rw [expTaylor8Q_eq hy2]; exact Real.sum_le_exp_of_nonneg (qToReal_nonneg y) 9
  have hs0 : qToReal (qFloor (expTaylor8Q y)) ≤ Real.exp (qToReal x / 16) :=
    (qFloor_le (by dsimp [expTaylor8Q]; positivity)).trans
      (ht_le.trans (Real.exp_le_exp.mpr hy_le))
  have hstep : ∀ {a : ℕ × ℕ} {b : ℝ}, 0 < a.2 → qToReal a ≤ b →
      0 < (sqDown a).2 ∧ qToReal (sqDown a) ≤ b ^ 2 := fun {a b} _ hab ↦ by
    refine ⟨by dsimp [sqDown, qFloor]; omega, ?_⟩
    have h1 := qFloor_le (p := qMul a a) (by dsimp [qMul]; positivity)
    rw [qToReal_mul] at h1; exact h1.trans (by nlinarith [qToReal_nonneg a])
  have h1 := hstep (by dsimp [qFloor]; omega) hs0
  have h2 := hstep h1.1 h1.2
  have h3 := hstep h2.1 h2.2
  have h4 := hstep h3.1 h3.2
  refine h4.2.trans_eq ?_
  iterate 4 rw [← Real.exp_nat_mul]
  congr 1; ring

private lemma exp_le_expHiQ {x : ℕ × ℕ} (hx : 0 < x.2) (hx16 : qToReal x ≤ 16) :
    Real.exp (qToReal x) ≤ qToReal (expHiQ x) := by
  set y := qCeil (x.1, x.2 * 16)
  have hy2 : 0 < y.2 := by dsimp [y, qCeil]; omega
  have hy_ge : qToReal x / 16 ≤ qToReal y :=
    le_trans (le_of_eq (by simp only [qToReal, Nat.cast_mul, Nat.cast_ofNat]; ring))
      (le_qCeil (p := (x.1, x.2 * 16)) (by positivity))
  have hx1_le : x.1 ≤ 16 * x.2 := by
    dsimp only [qToReal] at hx16
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hx)).mp hx16
  have hy_le1 : qToReal y ≤ 1 := by
    dsimp only [y, qToReal, qCeil]
    rw [div_le_one (by norm_num)]
    have hmul : x.1 * 1000000 ≤ 16 * x.2 * 1000000 := Nat.mul_le_mul_right _ hx1_le
    have hx2_pos : 0 < x.2 * 16 := by positivity
    have hdiv : (x.1 * 1000000 + x.2 * 16 - 1) / (x.2 * 16) < 1000000 + 1 :=
      (Nat.div_lt_iff_lt_mul hx2_pos).mpr (by omega)
    exact_mod_cast Nat.le_of_lt_succ hdiv
  have ht_ge : Real.exp (qToReal y) ≤ qToReal (expTaylor8HiQ y) := by
    have h := Real.exp_bound' (qToReal_nonneg y) hy_le1 (by decide : 0 < 9)
    refine h.trans_eq ?_
    rw [expTaylor8HiQ, qToReal_add (by dsimp [expTaylor8Q]; positivity) (by positivity),
      expTaylor8Q_eq hy2]
    congr 1
    simp only [qToReal]; push_cast
    have h9 : (Nat.factorial 9 * 9 : ℝ) = 3265920 := by
      exact_mod_cast (by decide : Nat.factorial 9 * 9 = 3265920)
    rw [h9, div_pow]; ring
  have hs0 : Real.exp (qToReal x / 16) ≤ qToReal (qCeil (expTaylor8HiQ y)) :=
    (Real.exp_le_exp.mpr hy_ge).trans (ht_ge.trans (le_qCeil (by
      dsimp [expTaylor8HiQ, qAdd, expTaylor8Q]; positivity)))
  have hstep : ∀ {b : ℝ} {a : ℕ × ℕ}, 0 ≤ b → 0 < a.2 → b ≤ qToReal a →
      0 < (sqUp a).2 ∧ b ^ 2 ≤ qToReal (sqUp a) := fun {b a} hb ha2 hba ↦ by
    refine ⟨by dsimp [sqUp, qCeil]; omega, ?_⟩
    have h1 : b ^ 2 ≤ qToReal (qMul a a) := by
      rw [qToReal_mul]; exact (pow_le_pow_left₀ hb hba 2).trans_eq (sq _)
    exact h1.trans (le_qCeil (mul_pos ha2 ha2))
  have h1 := hstep (Real.exp_pos _).le (by dsimp [qCeil]; omega) hs0
  have h2 := hstep (by positivity) h1.1 h1.2
  have h3 := hstep (by positivity) h2.1 h2.2
  have h4 := hstep (by positivity) h3.1 h3.2
  refine le_trans ?_ h4.2
  iterate 4 rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

private def checkSmallNCore (p n : ℕ) (sb3 sb2n3 sb24 expMuLo expMuHi rhsLo : ℕ × ℕ) : Bool :=
  let piLo : ℕ × ℕ := (314159, 100000)
  let piHi : ℕ × ℕ := (314160, 100000)
  let muLo : ℕ × ℕ := (piLo.1 * sb24.1, piLo.2 * 10000 * 6)
  let muHi : ℕ × ℕ := (piHi.1 * sb24.2, piHi.2 * 10000 * 6)
  let lhsLo : ℕ × ℕ := (4 * n * p * sb3.1, 10000)
  let lhsHi : ℕ × ℕ := (4 * n * p * sb3.2, 10000)
  let fac : ℕ × ℕ := (24 * n, 24 * n - 1)
  let leadLo := qMul (qMul fac expMuLo) (muLo.1 - muLo.2, muLo.1)
  let leadHi := qMul (qMul fac expMuHi) (muHi.1 - muHi.2, muHi.1)
  let cLo := qMul piLo (sb2n3.1, 30000)
  qLe (1, 1) muLo && !(muLo.1 == muLo.2) && qLe muHi (16, 1) && qLe cLo (32, 1) &&
    qSubLe lhsHi leadLo rhsLo && qSubLe leadHi lhsLo rhsLo

private def checkSmallNWith (p n : ℕ) : Bool :=
  if n = 0 then false else
  let sb3 := sqrtBounds (3 * 1 * 100000000)
  let sb2n3 := sqrtBounds (2 * n * 3 * 100000000)
  let sb24 := sqrtBounds ((24 * n - 1) * 1 * 100000000)
  let muLo : ℕ × ℕ := (314159 * sb24.1, 100000 * 10000 * 6)
  let muHi : ℕ × ℕ := (314160 * sb24.2, 100000 * 10000 * 6)
  let cLo2 : ℕ × ℕ := (314159 * sb2n3.1, 100000 * 30000 * 2)
  checkSmallNCore p n sb3 sb2n3 sb24 (expLoQ muLo) (expHiQ muHi) (expLoQ cLo2)

private def checkAllSmallN : Bool :=
  let plist := pentagonalList 36
  (List.range 36).all fun i ↦ checkSmallNWith (plist.getD (i + 1) 0).toNat (i + 1)

private theorem checkAllSmallN_eq_true : checkAllSmallN = true := by
  decide

private lemma checkSmallNWith_card_eq_true {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 36) :
    checkSmallNWith (Fintype.card (Nat.Partition n)) n = true := by
  have hall := List.all_eq_true.mp checkAllSmallN_eq_true (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at hall
  have hcard : ((pentagonalList 36).getD n 0).toNat = Fintype.card (Nat.Partition n) := by
    rw [(pentagonalList_spec 36).2 n hn2, Int.toNat_natCast]
  rwa [hcard] at hall

private lemma sqrtBounds_fst_div_le {a b : ℕ} (hb : 0 < b) :
    ((sqrtBounds (a * b * 100000000)).1 : ℝ) / ((b * 10000 : ℕ) : ℝ) ≤
      Real.sqrt ((a : ℝ) / (b : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : ((sqrtBounds (a * b * 100000000)).1 : ℝ) ^ 2 ≤
      (a : ℝ) * (b : ℝ) * 100000000 := by
    exact_mod_cast (sqrtBounds_spec (a * b * 100000000)).1
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_pow, Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) hbR]; nlinarith

private lemma le_sqrtBounds_snd_div {a b : ℕ} (hb : 0 < b) :
    Real.sqrt ((a : ℝ) / (b : ℝ)) ≤
      ((sqrtBounds (a * b * 100000000)).2 : ℝ) / ((b * 10000 : ℕ) : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (a : ℝ) * (b : ℝ) * 100000000 ≤
      ((sqrtBounds (a * b * 100000000)).2 : ℝ) ^ 2 := by
    exact_mod_cast (sqrtBounds_spec (a * b * 100000000)).2
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_pow, Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ hbR (by positivity)]; nlinarith

private lemma checkSmallNCore_sound {n : ℕ} (hn1 : 1 ≤ n) {mu_val lead_val : ℝ}
    (hmu_eq : mu_val = Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))
    (hlead_eq : lead_val = ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
      Real.exp (mu_val - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (1 - 1 / mu_val))
    (sb3 sb2n3 sb24 expMuLo expMuHi rhsLo : ℕ × ℕ)
    (hsq3Lo : (sb3.1 : ℝ) / 10000 ≤ Real.sqrt 3)
    (hsq3Hi : Real.sqrt 3 ≤ (sb3.2 : ℝ) / 10000)
    (hsq2n3Lo : (sb2n3.1 : ℝ) / 30000 ≤ Real.sqrt (2 * (n : ℝ) / 3))
    (hsq24Lo : (sb24.1 : ℝ) / 10000 ≤ Real.sqrt ((24 * n - 1 : ℕ) : ℝ))
    (hsq24Hi : Real.sqrt ((24 * n - 1 : ℕ) : ℝ) ≤ (sb24.2 : ℝ) / 10000)
    (hexpLo_den : 0 < expMuLo.2) (hexpHi_den : 0 < expMuHi.2) (hrhs_den : 0 < rhsLo.2)
    (hexp_mu_lo : qToReal expMuLo ≤ Real.exp mu_val)
    (hexp_mu_hi_imp :
      qToReal (314160 * sb24.2, 100000 * 10000 * 6) ≤ 16 → Real.exp mu_val ≤ qToReal expMuHi)
    (hrhs_le : qToReal rhsLo ≤
      Real.exp ((314159 / 100000 : ℝ) * ((sb2n3.1 : ℝ) / 30000) / 2))
    (hchk : checkSmallNCore (Fintype.card (Nat.Partition n)) n
      sb3 sb2n3 sb24 expMuLo expMuHi rhsLo = true) :
    |(Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) - lead_val| ≤
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  dsimp only [checkSmallNCore] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h1mu, hmu_ne⟩, hmu16⟩, _⟩, hbd1⟩, hbd2⟩
  let piLo : ℕ × ℕ := (314159, 100000)
  let piHi : ℕ × ℕ := (314160, 100000)
  let muLo : ℕ × ℕ := (piLo.1 * sb24.1, piLo.2 * 10000 * 6)
  let muHi : ℕ × ℕ := (piHi.1 * sb24.2, piHi.2 * 10000 * 6)
  let lhsLo : ℕ × ℕ := (4 * n * Fintype.card (Nat.Partition n) * sb3.1, 10000)
  let lhsHi : ℕ × ℕ := (4 * n * Fintype.card (Nat.Partition n) * sb3.2, 10000)
  let fac : ℕ × ℕ := (24 * n, 24 * n - 1)
  let oneSubInvLo : ℕ × ℕ := (muLo.1 - muLo.2, muLo.1)
  let oneSubInvHi : ℕ × ℕ := (muHi.1 - muHi.2, muHi.1)
  let leadLo := qMul (qMul fac expMuLo) oneSubInvLo
  let leadHi := qMul (qMul fac expMuHi) oneSubInvHi
  have hmuLo_den : 0 < muLo.2 := by norm_num [muLo, piLo]
  have hmuHi_den : 0 < muHi.2 := by norm_num [muHi, piHi]
  have h1lt_muLo : 1 < qToReal muLo := by
    have h1muR : 1 ≤ qToReal muLo := by
      simpa [qToReal] using (qLe_iff (by norm_num) hmuLo_den).mp h1mu
    have hne : qToReal muLo ≠ 1 := by
      dsimp only [qToReal]
      rw [ne_eq, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hmuLo_den.ne')]
      exact_mod_cast hmu_ne
    exact lt_of_le_of_ne h1muR hne.symm
  have hmuLo_num_gt : muLo.2 < muLo.1 := by
    exact_mod_cast (one_lt_div (Nat.cast_pos.mpr hmuLo_den)).mp h1lt_muLo
  have hmu16R : qToReal muHi ≤ 16 := by
    simpa [qToReal] using (qLe_iff hmuHi_den (by norm_num)).mp hmu16
  have hexp_mu_hi : Real.exp mu_val ≤ qToReal expMuHi := hexp_mu_hi_imp hmu16R
  have hpiLo : qToReal piLo ≤ Real.pi := by
    have h := Real.pi_gt_d6; simp only [qToReal, piLo, Nat.cast_ofNat]; linarith
  have hpiHi : Real.pi ≤ qToReal piHi := by
    have h := Real.pi_lt_d6; simp only [qToReal, piHi, Nat.cast_ofNat]; linarith
  have hmuLo_le : qToReal muLo ≤ mu_val := by
    rw [hmu_eq, show qToReal muLo = qToReal piLo * ((sb24.1 : ℝ) / 10000) / 6 by
      simp only [qToReal, muLo, Nat.cast_mul, Nat.cast_ofNat]; ring]
    linarith [mul_le_mul hpiLo hsq24Lo (by positivity) Real.pi_pos.le]
  have hmuHi_ge : mu_val ≤ qToReal muHi := by
    rw [hmu_eq, show qToReal muHi = qToReal piHi * ((sb24.2 : ℝ) / 10000) / 6 by
      simp only [qToReal, muHi, Nat.cast_mul, Nat.cast_ofNat]; ring]
    linarith [mul_le_mul hpiHi hsq24Hi (Real.sqrt_nonneg _) (qToReal_nonneg piHi)]
  set A : ℝ := (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ))
  set B : ℝ := ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) * Real.exp mu_val * (1 - 1 / mu_val)
  set c : ℝ := Real.pi * Real.sqrt (2 * (n : ℝ) / 3)
  have hA_eq : A = ((4 * n * Fintype.card (Nat.Partition n) : ℕ) : ℝ) * Real.sqrt 3 := by
    dsimp only [A]; push_cast; ring
  have hlhs_lo : qToReal lhsLo ≤ A := by
    rw [show qToReal lhsLo = ((4 * n * Fintype.card (Nat.Partition n) : ℕ) : ℝ) *
      ((sb3.1 : ℝ) / 10000) by
        simp only [qToReal, lhsLo, Nat.cast_mul, Nat.cast_ofNat]; ring, hA_eq]
    exact mul_le_mul_of_nonneg_left hsq3Lo (Nat.cast_nonneg _)
  have hlhs_hi : A ≤ qToReal lhsHi := by
    rw [show qToReal lhsHi = ((4 * n * Fintype.card (Nat.Partition n) : ℕ) : ℝ) *
      ((sb3.2 : ℝ) / 10000) by
        simp only [qToReal, lhsHi, Nat.cast_mul, Nat.cast_ofNat]; ring, hA_eq]
    exact mul_le_mul_of_nonneg_left hsq3Hi (Nat.cast_nonneg _)
  have hmu_gt1 : 1 < mu_val := h1lt_muLo.trans_le hmuLo_le
  have hmuHi_num_gt : muHi.2 < muHi.1 := by
    exact_mod_cast (one_lt_div (Nat.cast_pos.mpr hmuHi_den)).mp (hmu_gt1.trans_le hmuHi_ge)
  have hfac_eq : qToReal fac = (24 * (n : ℝ)) / ((24 * n - 1 : ℕ) : ℝ) := by
    simp only [qToReal, fac, Nat.cast_mul, Nat.cast_ofNat]
  have hosi_lo : qToReal oneSubInvLo = 1 - 1 / qToReal muLo := by
    simp only [qToReal, oneSubInvLo, Nat.cast_sub hmuLo_num_gt.le]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : muLo.1 ≠ 0)), Nat.cast_ne_zero.mpr hmuLo_den.ne']
  have hosi_hi : qToReal oneSubInvHi = 1 - 1 / qToReal muHi := by
    simp only [qToReal, oneSubInvHi, Nat.cast_sub hmuHi_num_gt.le]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : muHi.1 ≠ 0)), Nat.cast_ne_zero.mpr hmuHi_den.ne']
  have hlead_lo : qToReal leadLo ≤ B := by
    have h1m : 0 ≤ 1 - 1 / qToReal muLo := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact h1lt_muLo.le
    dsimp only [B, leadLo]; rw [← hfac_eq, qToReal_mul, qToReal_mul, hosi_lo]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_mu_lo (qToReal_nonneg fac))
      (by gcongr) h1m (mul_nonneg (qToReal_nonneg fac) (Real.exp_pos _).le)
  have hlead_hi : B ≤ qToReal leadHi := by
    have h1m : 0 ≤ 1 - 1 / mu_val := by rw [sub_nonneg, div_le_one (by linarith)]; exact hmu_gt1.le
    dsimp only [B, leadHi]; rw [← hfac_eq, qToReal_mul, qToReal_mul, hosi_hi]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_mu_hi (qToReal_nonneg fac))
      (by gcongr) h1m (mul_nonneg (qToReal_nonneg fac) (qToReal_nonneg expMuHi))
  have hrhs_lo : qToReal rhsLo ≤ Real.exp (c / 2) := by
    refine hrhs_le.trans (Real.exp_le_exp.mpr ?_)
    have hmul : (314159 / 100000 : ℝ) * ((sb2n3.1 : ℝ) / 30000) ≤ c :=
      mul_le_mul hpiLo hsq2n3Lo (by positivity) Real.pi_pos.le
    linarith
  have hleadLo_den : 0 < leadLo.2 :=
    mul_pos (mul_pos (by dsimp [fac]; omega) hexpLo_den) (by dsimp [oneSubInvLo]; omega)
  have hleadHi_den : 0 < leadHi.2 :=
    mul_pos (mul_pos (by dsimp [fac]; omega) hexpHi_den) (by dsimp [oneSubInvHi]; omega)
  have hbd1R := (qSubLe_iff (by dsimp [lhsHi]; norm_num) hleadLo_den hrhs_den).mp hbd1
  have hbd2R := (qSubLe_iff hleadHi_den (by dsimp [lhsLo]; norm_num) hrhs_den).mp hbd2
  have hAB : |A - B| ≤ Real.exp (c / 2) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hlead_exp : lead_val = B / Real.exp c := by
    rw [hlead_eq]; dsimp only [B, c]; rw [Real.exp_sub]; ring
  have hec_pos : 0 < Real.exp c := Real.exp_pos c
  rw [show A / Real.exp c - lead_val = (A - B) / Real.exp c by rw [hlead_exp]; ring,
    abs_div, abs_of_pos hec_pos, div_le_iff₀ hec_pos]
  exact hAB.trans_eq (by rw [← Real.exp_add]; congr 1; dsimp only [c]; ring)

/-- Verified uniform exponential error bound for every integer $n$ with $1 \le n \le 36$: when
`mu_val` equals $\frac{\pi}{6}\sqrt{24n - 1}$ and `lead_val` equals
$\frac{24n}{24n - 1}\exp(\mu - \pi\sqrt{2n/3})(1 - 1/\mu)$ (with $\mu = \mathrm{mu\_val}$), the
normalized partition function satisfies
$|4\sqrt{3}\,n\,p(n) / \exp(\pi\sqrt{2n/3}) - \mathrm{lead\_val}| \le$
$\exp(-\frac{\pi}{2}\sqrt{2n/3})$. -/
theorem abs_leading_sub_rademacherLead_le_of_le_thirtySix {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 36) {mu_val lead_val : ℝ}
    (hmu_eq : mu_val = Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))
    (hlead_eq : lead_val = ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
      Real.exp (mu_val - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (1 - 1 / mu_val)) :
    |(Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) - lead_val| ≤
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hchk := checkSmallNWith_card_eq_true hn1 hn2
  have hn0 : n ≠ 0 := by omega
  rw [checkSmallNWith, ite_eq_right hn0] at hchk
  dsimp only at hchk
  set sb3 := sqrtBounds (3 * 1 * 100000000)
  set sb2n3 := sqrtBounds (2 * n * 3 * 100000000)
  set sb24 := sqrtBounds ((24 * n - 1) * 1 * 100000000)
  have hsq3Lo : (sb3.1 : ℝ) / 10000 ≤ Real.sqrt 3 := by
    simpa [sb3] using sqrtBounds_fst_div_le (a := 3) (b := 1) one_pos
  have hsq3Hi : Real.sqrt 3 ≤ (sb3.2 : ℝ) / 10000 := by
    simpa [sb3] using le_sqrtBounds_snd_div (a := 3) (b := 1) one_pos
  have hsq2n3Lo : (sb2n3.1 : ℝ) / 30000 ≤ Real.sqrt (2 * (n : ℝ) / 3) := by
    simpa [sb2n3] using sqrtBounds_fst_div_le (a := 2 * n) (b := 3) (by omega)
  have hsq24Lo : (sb24.1 : ℝ) / 10000 ≤ Real.sqrt ((24 * n - 1 : ℕ) : ℝ) := by
    simpa [sb24] using sqrtBounds_fst_div_le (a := 24 * n - 1) (b := 1) one_pos
  have hsq24Hi : Real.sqrt ((24 * n - 1 : ℕ) : ℝ) ≤ (sb24.2 : ℝ) / 10000 := by
    simpa [sb24] using le_sqrtBounds_snd_div (a := 24 * n - 1) (b := 1) one_pos
  have hpiLo : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hpiHi : Real.pi ≤ (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hmuLo_le : qToReal (314159 * sb24.1, 100000 * 10000 * 6) ≤ mu_val := by
    rw [hmu_eq, show qToReal (314159 * sb24.1, 100000 * 10000 * 6) =
      (314159 / 100000 : ℝ) * ((sb24.1 : ℝ) / 10000) / 6 by
        simp only [qToReal, Nat.cast_mul, Nat.cast_ofNat]; ring]
    linarith [mul_le_mul hpiLo hsq24Lo (by positivity) Real.pi_pos.le]
  have hmuHi_ge : mu_val ≤ qToReal (314160 * sb24.2, 100000 * 10000 * 6) := by
    rw [hmu_eq, show qToReal (314160 * sb24.2, 100000 * 10000 * 6) =
      (314160 / 100000 : ℝ) * ((sb24.2 : ℝ) / 10000) / 6 by
        simp only [qToReal, Nat.cast_mul, Nat.cast_ofNat]; ring]
    linarith [mul_le_mul hpiHi hsq24Hi (Real.sqrt_nonneg _) (by positivity)]
  have hrhs_eq : qToReal (314159 * sb2n3.1, 100000 * 30000 * 2) ≤
      (314159 / 100000 : ℝ) * ((sb2n3.1 : ℝ) / 30000) / 2 :=
    le_of_eq (by simp only [qToReal, Nat.cast_mul, Nat.cast_ofNat]; ring)
  exact checkSmallNCore_sound hn1 hmu_eq hlead_eq sb3 sb2n3 sb24
    (expLoQ (314159 * sb24.1, 100000 * 10000 * 6))
    (expHiQ (314160 * sb24.2, 100000 * 10000 * 6))
    (expLoQ (314159 * sb2n3.1, 100000 * 30000 * 2))
    hsq3Lo hsq3Hi hsq2n3Lo hsq24Lo hsq24Hi
    (@expLoQ_den_pos (314159 * sb24.1, 100000 * 10000 * 6))
    (@expHiQ_den_pos (314160 * sb24.2, 100000 * 10000 * 6))
    (@expLoQ_den_pos (314159 * sb2n3.1, 100000 * 30000 * 2))
    ((@expLoQ_le_exp (314159 * sb24.1, 100000 * 10000 * 6) (by norm_num)).trans
      (Real.exp_le_exp.mpr hmuLo_le))
    (fun hmu16R ↦ (Real.exp_le_exp.mpr hmuHi_ge).trans
      (@exp_le_expHiQ (314160 * sb24.2, 100000 * 10000 * 6) (by norm_num) hmu16R))
    ((@expLoQ_le_exp (314159 * sb2n3.1, 100000 * 30000 * 2) (by norm_num)).trans
      (Real.exp_le_exp.mpr hrhs_eq))
    hchk


end Papers.arxiv_2402_07115

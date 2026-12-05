module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.GeneralizedHammingWeight.SubspaceIntersection
public import PaperLib.InformationTheory.GeneralizedHammingWeight.SupportWeightDistribution
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.InformationTheory.Coding.GriesmerSums

/-!
# Projective Simplex Matrix and Coordinate-Subspace Helpers

This module provides shared $q$-adic arithmetic identities, sequence extensions, projective
simplex generator matrices, and coordinate-subspace intersection dimension formulas used in
formalizing Section 3 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu, *"Optimal Few-GHW
Linear Codes and Their Subcode Support Weight Distributions"* (`arXiv:2408.10005v1`).

## Main declarations

* `Papers.arxiv_2408_10005.sub_one_mul_pow_sub_one_div`,
  `Papers.arxiv_2408_10005.pow_sub_one_div_eq_sum`,
  `Papers.arxiv_2408_10005.pow_sub_pow_div_eq_sum_Ico`,
  `Papers.arxiv_2408_10005.pow_sub_one_div_sub_eq`: exact $q$-adic quotient identities.
* `Papers.arxiv_2408_10005.extendSeq`,
  `Papers.arxiv_2408_10005.extendSeqMono`,
  `Papers.arxiv_2408_10005.monotone_zero_one_classify`,
  `Papers.arxiv_2408_10005.prod_rOne_eq_pow_sub_pow_div`: flag-dimension sequence extensions
  and $1$-subcode product evaluation.
* `Papers.arxiv_2408_10005.simplexGenMatrix`,
  `Papers.arxiv_2408_10005.linearIndependent_row_of_simplexCompl`,
  `Papers.arxiv_2408_10005.colMemSubspaceCount_simplexGenMatrix`: projective simplex generator
  matrix $S_{q,k}$ and subspace column counting.
* `Papers.arxiv_2408_10005.coordSpan`,
  `Papers.arxiv_2408_10005.coordPrefixSubspace`,
  `Papers.arxiv_2408_10005.finrank_inf_coordPrefixSubspace_ge`,
  `Papers.arxiv_2408_10005.finrank_inf_sub_le`: coordinate-span subspaces and Grassmann
  intersection bounds.
* `Papers.arxiv_2408_10005.ModifiedSimplex1Idx`,
  `Papers.arxiv_2408_10005.modifiedSimplexGen1`,
  `Papers.arxiv_2408_10005.modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.card_modifiedSimplex1Idx`,
  `Papers.arxiv_2408_10005.finrank_modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.colMemSubspaceCount_modifiedSimplexGen1`,
  `Papers.arxiv_2408_10005.modifiedSimplexJr`,
  `Papers.arxiv_2408_10005.modifiedSimplex1Z`,
  `Papers.arxiv_2408_10005.modifiedSimplex1SSWD`: first modified simplex construction,
  parameters, column counting, and SSWD index/formula definitions.

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Section 3 preliminaries and
  Section 3.1 construction (`\label{de}`, `\label{xxd2}`).
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Elementary $q$-adic arithmetic and sequence helpers -/

section Helpers

/-- Geometric sum identity `(q - 1) * ((q ^ m - 1) / (q - 1)) = q ^ m - 1` for `2 ≤ q`. -/
theorem sub_one_mul_pow_sub_one_div {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (q - 1) * ((q ^ m - 1) / (q - 1)) = q ^ m - 1 := by
  have h := InformationTheory.sub_one_mul_sum_range_pow q m
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact division identity `(q ^ m - 1) / (q - 1) = ∑ a ∈ Finset.range m, q ^ a` for `2 ≤ q`. -/
theorem pow_sub_one_div_eq_sum {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (q ^ m - 1) / (q - 1) = ∑ a ∈ Finset.range m, q ^ a := by
  rw [← InformationTheory.sub_one_mul_sum_range_pow q m, Nat.mul_div_cancel_left _ (by omega)]

/-- Interval sum identity `(q ^ b - q ^ a) / (q - 1) = ∑ i ∈ Finset.Ico a b, q ^ i` for `2 ≤ q`
and `a ≤ b`. -/
theorem pow_sub_pow_div_eq_sum_Ico {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    (q ^ b - q ^ a) / (q - 1) = ∑ i ∈ Finset.Ico a b, q ^ i := by
  have hpow : q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hab]
  have hmul : q ^ b - q ^ a = (q - 1) * (q ^ a * ∑ i ∈ Finset.range (b - a), q ^ i) := by
    rw [hpow, ← InformationTheory.sub_one_mul_sum_range_pow q (b - a), ← mul_assoc,
      mul_comm (q ^ a) (q - 1), mul_assoc]
  rw [hmul, Nat.mul_div_cancel_left _ (by omega), Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add]

/-- Consecutive-power quotient `(q ^ n - q ^ (n - 1)) / (q - 1) = q ^ (n - 1)` for `2 ≤ q` and
`1 ≤ n`. -/
theorem pow_sub_pow_div_pred {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (q ^ n - q ^ (n - 1)) / (q - 1) = q ^ (n - 1) := by
  rw [pow_sub_pow_div_eq_sum_Ico hq (Nat.sub_le n 1)]
  have hico : Finset.Ico (n - 1) n = {n - 1} := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hico, Finset.sum_singleton]

/-- Exact divisibility `(q - 1) * ((q ^ b - q ^ a) / (q - 1)) = q ^ b - q ^ a` for `a ≤ b`. -/
theorem sub_one_mul_pow_sub_pow_div {q a b : ℕ} (hab : a ≤ b) :
    (q - 1) * ((q ^ b - q ^ a) / (q - 1)) = q ^ b - q ^ a := by
  have hpow : q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hab]
  have hdvd : (q - 1) ∣ (q ^ b - q ^ a) := by
    rw [hpow]
    exact dvd_mul_of_dvd_right
      ⟨∑ i ∈ Finset.range (b - a), q ^ i,
        (InformationTheory.sub_one_mul_sum_range_pow q (b - a)).symm⟩ _
  exact Nat.mul_div_cancel' hdvd

/-- Difference of `q`-adic quotients `(q ^ b - 1) / (q - 1) - (q ^ a - 1) / (q - 1)` for `2 ≤ q`
and `a ≤ b`. -/
theorem pow_sub_one_div_sub_eq {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    (q ^ b - 1) / (q - 1) - (q ^ a - 1) / (q - 1) = (q ^ b - q ^ a) / (q - 1) := by
  rw [pow_sub_one_div_eq_sum hq b, pow_sub_one_div_eq_sum hq a, pow_sub_pow_div_eq_sum_Ico hq hab]
  have hadd := Finset.sum_range_add_sum_Ico (fun i ↦ q ^ i) hab
  omega

/-- Monotonicity of `(q ^ m - 1) / (q - 1)` in `m` for `2 ≤ q`. -/
theorem pow_sub_one_div_mono {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    (q ^ a - 1) / (q - 1) ≤ (q ^ b - 1) / (q - 1) := by
  rw [pow_sub_one_div_eq_sum hq a, pow_sub_one_div_eq_sum hq b]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Strict upper bound `(q ^ m - 1) / (q - 1) < q ^ (k - 1)` whenever `2 ≤ q` and `m < k`. -/
theorem pow_sub_one_div_lt_pow_pred {q : ℕ} (hq : 2 ≤ q) {m k : ℕ} (hm : m < k) :
    (q ^ m - 1) / (q - 1) < q ^ (k - 1) := by
  have hle : (q ^ m - 1) / (q - 1) ≤ (q ^ (k - 1) - 1) / (q - 1) :=
    pow_sub_one_div_mono hq (by omega)
  have hdiv : (q ^ (k - 1) - 1) / (q - 1) ≤ q ^ (k - 1) - 1 := Nat.div_le_self _ _
  have hpos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Upper bound `(q ^ m - 1) / (q - 1) ≤ (q ^ k - q ^ (k - r)) / (q - 1)` when `2 ≤ q`,
`1 ≤ r ≤ k`, and `m < k`. -/
theorem pow_sub_one_div_le_pow_sub_pow_div {q m k r : ℕ} (hq : 2 ≤ q) (hm : m < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (q ^ m - 1) / (q - 1) ≤ (q ^ k - q ^ (k - r)) / (q - 1) := by
  have hlt_pow := pow_sub_one_div_lt_pow_pred hq hm
  have hk1_mem : k - 1 ∈ Finset.Ico (k - r) k := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hle_sum := Finset.single_le_sum (f := fun a ↦ q ^ a) (fun _ _ ↦ Nat.zero_le _) hk1_mem
  rw [pow_sub_pow_div_eq_sum_Ico hq (by omega : k - r ≤ k)]
  omega

/-- Reindexing a sum over `Fin s` as a sum over `Finset.Icc 1 s`. -/
theorem sum_fin_eq_sum_Icc (s : ℕ) (g : ℕ → ℕ) :
    ∑ i : Fin s, g (i.1 + 1) = ∑ i ∈ Finset.Icc 1 s, g i := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1)) s]
  simp [add_comm]

/-- Reindexing a sum over `Finset.Icc 2 s` as a sum over `Fin (s - 1)` when `1 ≤ s`. -/
theorem sum_Icc_two_eq_sum_fin_sub {s : ℕ} (hs : 1 ≤ s) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 2 s, g i = ∑ i : Fin (s - 1), g (i.1 + 2) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
    show s + 1 - 2 = s - 1 by omega, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 2)) (s - 1)]
  simp [add_comm]

/-- Splitting a sum over `Finset.Icc a c` at `b` when `a ≤ b + 1` and `b ≤ c`. -/
theorem sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc a c, g i =
      (∑ i ∈ Finset.Icc a b, g i) + (∑ i ∈ Finset.Icc (b + 1) c, g i) := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Summing `c - f i` over a finite set `S` when `f i ≤ c` on `S`. -/
theorem sum_sub_eq_mul_sub {ι : Type*} (S : Finset ι) (c : ℕ) (f : ι → ℕ)
    (hle : ∀ i ∈ S, f i ≤ c) :
    (∑ i ∈ S, (c - f i)) = S.card * c - ∑ i ∈ S, f i := by
  have hadd : (∑ i ∈ S, (c - f i)) + ∑ i ∈ S, f i = S.card * c := by
    rw [← Finset.sum_add_distrib]
    have hcon : ∀ i ∈ S, (c - f i) + f i = c := fun i hi ↦ Nat.sub_add_cancel (hle i hi)
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
  have hle_sum : ∑ i ∈ S, f i ≤ S.card * c :=
    (Finset.sum_le_sum hle).trans (by simp)
  omega

/-- Cardinality of `{i : Fin k | a ≤ i.1 ∧ i.1 < b}` equals `b - a` when `a ≤ b ≤ k`. -/
theorem card_filter_Ico_fin {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  have heq : (Finset.univ.filter fun i : Fin k ↦ a ≤ i.1 ∧ i.1 < b) =
      (Finset.range (b - a)).attach.image fun j ↦ ⟨a + j.1, by
        have := Finset.mem_range.mp j.2; omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨i.1 - a, by omega, by omega⟩, fun ⟨j, hj, hij⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun x y hxy ↦
    Subtype.ext (Nat.add_left_cancel (Fin.ext_iff.mp hxy))), Finset.card_attach, Finset.card_range]

/-- Monotonicity on `Finset.Iic (s + 1)` from step-by-step strict increase
`∀ i ≤ s, u i < u (i + 1)`. -/
theorem le_of_lt_succ {s : ℕ} {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s + 1) : u a ≤ u b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt := hu (a + d) (by omega)
    have hle := ih (by omega) (by omega)
    rw [← add_assoc]
    omega

/-- Strict monotonicity on `Finset.Iic (s + 1)` from `∀ i ≤ s, u i < u (i + 1)`. -/
theorem lt_of_lt_succ {s : ℕ} {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1))
    {a b : ℕ} (hab : a < b) (hb : b ≤ s + 1) : u a < u b := by
  have h1 := hu a (by omega)
  have h2 := le_of_lt_succ hu (by omega : a + 1 ≤ b) hb
  omega

/-- Lower bound `i ≤ u i` for `i ≤ s + 1` from step-by-step strict increase. -/
theorem id_le_of_lt_succ {s : ℕ} {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1))
    {i : ℕ} (hi : i ≤ s + 1) : i ≤ u i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := hu i (by omega)
    have hle := ih (by omega)
    omega

/-- Lower bound `2 ≤ k` when `1 ≤ s`, `u (s + 1) = k`, and `∀ i ≤ s, u i < u (i + 1)`. -/
theorem two_le_of_lt_succ {s k : ℕ} {u : ℕ → ℕ} (hs : 1 ≤ s)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) : 2 ≤ k := by
  have h := id_le_of_lt_succ hu le_rfl
  omega

/-- Extends a finite sequence `v : Fin s → ℕ` to `ℕ → ℕ` with `0` at index `0` and `top` at index
`s + 1`. -/
def extendSeq (s top : ℕ) (v : Fin s → ℕ) (i : ℕ) : ℕ :=
  if _h1 : 1 ≤ i then
    if h2 : i ≤ s then v ⟨i - 1, by omega⟩
    else if i = s + 1 then top else 0
  else 0

/-- Defining equation for `extendSeq`. -/
theorem extendSeq_def (s top : ℕ) (v : Fin s → ℕ) (i : ℕ) :
    extendSeq s top v i =
      if _h1 : 1 ≤ i then
        if h2 : i ≤ s then v ⟨i - 1, by omega⟩
        else if i = s + 1 then top else 0
      else 0 :=
  rfl

/-- At index `0`, `extendSeq s top v 0 = 0`. -/
@[simp]
theorem extendSeq_zero (s top : ℕ) (v : Fin s → ℕ) : extendSeq s top v 0 = 0 := by
  rw [extendSeq_def]
  simp

/-- At index `s + 1`, `extendSeq s top v (s + 1) = top`. -/
@[simp]
theorem extendSeq_succ_top (s top : ℕ) (v : Fin s → ℕ) :
    extendSeq s top v (s + 1) = top := by
  rw [extendSeq_def]
  have h1 : 1 ≤ s + 1 := Nat.succ_pos s
  have h2 : ¬ s + 1 ≤ s := Nat.not_succ_le_self s
  rw [dite_eq_left h1, dite_eq_right h2, ite_eq_left rfl]

/-- For `i : Fin s`, `extendSeq s top v (i.1 + 1) = v i`. -/
@[simp]
theorem extendSeq_succ_fin (s top : ℕ) (v : Fin s → ℕ) (i : Fin s) :
    extendSeq s top v (i.1 + 1) = v i := by
  rw [extendSeq_def]
  have h1 : 1 ≤ i.1 + 1 := Nat.succ_pos i.1
  have h2 : i.1 + 1 ≤ s := i.2
  rw [dite_eq_left h1, dite_eq_left h2]
  rfl

/-- For `1 ≤ i ≤ s`, `extendSeq s top v i = v ⟨i - 1, _⟩`. -/
theorem extendSeq_of_one_le_le {s top : ℕ} (v : Fin s → ℕ) {i : ℕ} (hi1 : 1 ≤ i) (his : i ≤ s) :
    extendSeq s top v i = v ⟨i - 1, by omega⟩ := by
  rw [extendSeq_def, dite_eq_left hi1, dite_eq_left his]

/-- Monotone extension of `extendSeq s top v` constant at `top` for `i ≥ s + 1`. -/
def extendSeqMono (s top : ℕ) (v : Fin s → ℕ) (i : ℕ) : ℕ :=
  if i ≤ s + 1 then extendSeq s top v i else top

/-- Defining equation for `extendSeqMono`. -/
theorem extendSeqMono_def (s top : ℕ) (v : Fin s → ℕ) (i : ℕ) :
    extendSeqMono s top v i = if i ≤ s + 1 then extendSeq s top v i else top :=
  rfl

/-- `extendSeqMono` agrees with `extendSeq` on all `i ≤ s + 1`. -/
@[simp]
theorem extendSeqMono_eq_of_le {s top : ℕ} (v : Fin s → ℕ) {i : ℕ} (hi : i ≤ s + 1) :
    extendSeqMono s top v i = extendSeq s top v i := by
  rw [extendSeqMono_def, ite_eq_left hi]

/-- `extendSeqMono s top v` is monotone on `ℕ` whenever `extendSeq s top v` is step-monotone on
`0 .. s`. -/
theorem monotone_extendSeqMono {s top : ℕ} {v : Fin s → ℕ}
    (hv : ∀ i ≤ s, extendSeq s top v i ≤ extendSeq s top v (i + 1)) :
    Monotone (extendSeqMono s top v) := by
  have hle : ∀ a b : ℕ, a ≤ b → b ≤ s + 1 → extendSeq s top v a ≤ extendSeq s top v b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans (hv (a + d) (by omega))
  intro a b hab
  rw [extendSeqMono_def, extendSeqMono_def]
  split_ifs with ha hb hb
  · exact hle a b hab hb
  · nth_rw 2 [← extendSeq_succ_top s top v]
    exact hle a (s + 1) ha le_rfl
  · omega
  · exact le_rfl

/-- Classifies any monotone function `δ : ℕ → ℕ` on `0 .. s + 1` with `δ 0 = 0` and
`δ (s + 1) = 1` as `fun i ↦ if i ≤ m then 0 else 1` for a unique `m ∈ Finset.Icc 0 s`. -/
theorem monotone_zero_one_classify {s : ℕ} {δ : ℕ → ℕ}
    (hmono : ∀ i ≤ s, δ i ≤ δ (i + 1)) (h0 : δ 0 = 0) (hs1 : δ (s + 1) = 1) :
    ∃! m : ℕ, m ∈ Finset.Icc 0 s ∧ ∀ i ≤ s + 1, δ i = if i ≤ m then 0 else 1 := by
  have hle_seq : ∀ a b : ℕ, a ≤ b → b ≤ s + 1 → δ a ≤ δ b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hmono (a + d) (by omega)
      rw [← add_assoc]
      omega
  let S : Finset ℕ := (Finset.Icc 0 s).filter fun i ↦ δ i = 0
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩, h0⟩
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup S ⟨0, h0S⟩ id
  have hm_icc : m ∈ Finset.Icc 0 s := (Finset.mem_filter.mp hm_mem).1
  have hm_le : m ≤ s := (Finset.mem_Icc.mp hm_icc).2
  have hm_zero : δ m = 0 := (Finset.mem_filter.mp hm_mem).2
  have hchar : ∀ i ≤ s + 1, δ i = if i ≤ m then 0 else 1 := by
    intro i hi
    split_ifs with him
    · have h1 := hle_seq i m him (by omega)
      omega
    · have h1 := hle_seq m i (by omega) hi
      have h2 := hle_seq i (s + 1) hi le_rfl
      have hi_ne : δ i ≠ 0 := by
        intro hiz
        have his : i ≤ s := by
          by_contra hnot
          have hieq : i = s + 1 := by clear him hm_eq; omega
          rw [hieq, hs1] at hiz
          exact one_ne_zero hiz
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, his⟩, hiz⟩
        have hle_m : i ≤ S.sup id := Finset.le_sup (f := id) hiS
        rw [hm_eq] at hle_m
        exact him hle_m
      omega
  refine ⟨m, ⟨hm_icc, hchar⟩, ?_⟩
  rintro m' ⟨hm'_icc, hchar'⟩
  have hm'_le : m' ≤ s := (Finset.mem_Icc.mp hm'_icc).2
  have hm'_zero : δ m' = 0 := by rw [hchar' m' (by omega)]; simp
  have hm_one : δ (m + 1) = 1 := by rw [hchar (m + 1) (by omega)]; simp
  have hm'_one : δ (m' + 1) = 1 := by rw [hchar' (m' + 1) (by omega)]; simp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : δ (m' + 1) = 0 := by rw [hchar (m' + 1) (by omega), ite_eq_left (by omega)]
    omega
  · have h1 : δ (m + 1) = 0 := by rw [hchar' (m + 1) (by omega), ite_eq_left (by omega)]
    omega

/-- Evaluates the $r = 1$ flag product along the sequence `v i = if i ≤ m then u i else u i - 1`.
-/
theorem prod_rOne_eq_pow_sub_pow_div {q s k m : ℕ} (hq : 2 ≤ q) (hm : m ≤ s)
    {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    (∏ i ∈ Finset.Icc 1 (s + 1),
      q ^ ((u (i - 1) - (if i - 1 ≤ m then u (i - 1) else u (i - 1) - 1)) *
        ((if i ≤ m then u i else u i - 1) -
          (if i - 1 ≤ m then u (i - 1) else u (i - 1) - 1))) *
        qBinom q (u i - u (i - 1))
          ((if i ≤ m then u i else u i - 1) -
            (if i - 1 ≤ m then u (i - 1) else u (i - 1) - 1))) =
      (q ^ (k - u m) - q ^ (k - u (m + 1))) / (q - 1) := by
  let w : ℕ → ℕ := fun i ↦ if i ≤ m then u i else u i - 1
  have hu_pos : ∀ i, 1 ≤ i → i ≤ s + 1 → 1 ≤ u i := fun i hi1 his ↦
    le_trans hi1 (id_le_of_lt_succ hu his)
  have hsplit : Finset.Icc 1 (s + 1) =
      (Finset.Icc 1 m ∪ {m + 1}) ∪ Finset.Icc (m + 2) (s + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 m) {m + 1} := by simp
  have hdisj2 : Disjoint (Finset.Icc 1 m ∪ {m + 1}) (Finset.Icc (m + 2) (s + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hi1 hi2
    omega
  have hp1 : (∏ i ∈ Finset.Icc 1 m,
      q ^ ((u (i - 1) - w (i - 1)) * (w i - w (i - 1))) *
        qBinom q (u i - u (i - 1)) (w i - w (i - 1))) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    obtain ⟨_, him⟩ := Finset.mem_Icc.mp hi
    have hw0 : w (i - 1) = u (i - 1) := ite_eq_left (by omega)
    have hw1 : w i = u i := ite_eq_left him
    rw [hw0, hw1, Nat.sub_self, zero_mul, pow_zero, one_mul, qBinom_self]
  have hp2 :
      q ^ ((u m - w m) * (w (m + 1) - w m)) *
        qBinom q (u (m + 1) - u m) (w (m + 1) - w m) =
      (q ^ (u (m + 1) - u m) - 1) / (q - 1) := by
    have hwm : w m = u m := ite_eq_left le_rfl
    have hwm1 : w (m + 1) = u (m + 1) - 1 := ite_eq_right (Nat.not_succ_le_self m)
    have hlt : u m < u (m + 1) := hu m hm
    rw [hwm, hwm1, Nat.sub_self, zero_mul, pow_zero, one_mul]
    have hsub : u (m + 1) - 1 - u m = (u (m + 1) - u m) - 1 := by omega
    rw [hsub, qBinom_symm q (by omega : 1 ≤ u (m + 1) - u m),
      ← qBinom_one_right_mul_sub_one q (u (m + 1) - u m),
      Nat.mul_div_cancel _ (by omega)]
  have hp3 : (∏ i ∈ Finset.Icc (m + 2) (s + 1),
      q ^ ((u (i - 1) - w (i - 1)) * (w i - w (i - 1))) *
        qBinom q (u i - u (i - 1)) (w i - w (i - 1))) =
      q ^ (k - u (m + 1)) := by
    have hterm : ∀ i ∈ Finset.Icc (m + 2) (s + 1),
        q ^ ((u (i - 1) - w (i - 1)) * (w i - w (i - 1))) *
          qBinom q (u i - u (i - 1)) (w i - w (i - 1)) =
        q ^ (u i - u (i - 1)) := by
      intro i hi
      obtain ⟨him, his⟩ := Finset.mem_Icc.mp hi
      have hw0 : w (i - 1) = u (i - 1) - 1 := ite_eq_right (by omega)
      have hw1 : w i = u i - 1 := ite_eq_right (by omega)
      have hpos0 : 1 ≤ u (i - 1) := hu_pos (i - 1) (by omega) (by omega)
      have hlt : u (i - 1) < u i := by
        simpa [show i - 1 + 1 = i by omega] using hu (i - 1) (by omega)
      have hsub : u i - 1 - (u (i - 1) - 1) = u i - u (i - 1) := by omega
      rw [hw0, hw1, show u (i - 1) - (u (i - 1) - 1) = 1 by omega, one_mul, hsub,
        qBinom_self, mul_one]
    rw [Finset.prod_congr rfl hterm]
    have htelescope : ∀ n, m + 1 ≤ n → n ≤ s + 1 →
        (∏ i ∈ Finset.Icc (m + 2) n, q ^ (u i - u (i - 1))) = q ^ (u n - u (m + 1)) := by
      intro n hmn hns
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero =>
        rw [add_zero, Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty, Nat.sub_self,
          pow_zero]
      | succ d ih =>
        have ih' := ih (by omega) (by omega)
        rw [← add_assoc, Finset.prod_Icc_succ_top (by omega : m + 2 ≤ m + 1 + d + 1),
          Nat.add_sub_cancel, ih', ← pow_add]
        have hle1 : u (m + 1) ≤ u (m + 1 + d) :=
          le_of_lt_succ hu (by omega) (by omega)
        have hle2 : u (m + 1 + d) ≤ u (m + 1 + d + 1) :=
          le_of_lt_succ hu (by omega) (by omega)
        rw [add_comm (u (m + 1 + d) - u (m + 1)), Nat.sub_add_sub_cancel hle2 hle1]
    rw [htelescope (s + 1) (by omega) le_rfl, huk]
  change (∏ i ∈ Finset.Icc 1 (s + 1),
      q ^ ((u (i - 1) - w (i - 1)) * (w i - w (i - 1))) *
        qBinom q (u i - u (i - 1)) (w i - w (i - 1))) = _
  rw [hsplit, Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton, hp1, hp3,
    one_mul]
  change (q ^ ((u m - w m) * (w (m + 1) - w m)) *
      qBinom q (u (m + 1) - u m) (w (m + 1) - w m)) * q ^ (k - u (m + 1)) = _
  rw [hp2]
  have hum1 : u (m + 1) ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
  have hum : u m ≤ u (m + 1) := (hu m hm).le
  have hmul : (q ^ (u (m + 1) - u m) - 1) * q ^ (k - u (m + 1)) =
      q ^ (k - u m) - q ^ (k - u (m + 1)) := by
    rw [Nat.mul_sub_right_distrib, one_mul, ← pow_add,
      show u (m + 1) - u m + (k - u (m + 1)) = k - u m by omega]
  have hdvd : (q - 1) ∣ (q ^ (u (m + 1) - u m) - 1) :=
    ⟨∑ a ∈ Finset.range (u (m + 1) - u m), q ^ a,
      (InformationTheory.sub_one_mul_sum_range_pow q _).symm⟩
  rw [Nat.div_mul_right_comm hdvd, hmul]

/-- Extracts pointwise values and support vanishing from a finite filter-image table equality. -/
theorem sswd_table_of_finset_eq {f g : ℕ → ℕ} {n : ℕ}
    (hfg : ∀ j, f j = g j) (hzero_gt : ∀ j, n < j → f j = 0)
    (S : Finset (ℕ × ℕ))
    (hcheck : ((Finset.Icc 0 n).filter fun j ↦ g j ≠ 0).image (fun j ↦ (j, g j)) = S) :
    (∀ p ∈ S, f p.1 = p.2) ∧ (∀ j, j ∉ S.image Prod.fst → f j = 0) := by
  refine ⟨fun p hp ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← hcheck, Finset.mem_image] at hp
    obtain ⟨j, _, rfl⟩ := hp
    exact hfg j
  · by_cases hjn : n < j
    · exact hzero_gt j hjn
    · rw [hfg j]
      by_contra hgj
      have hj_mem : j ∈ (Finset.Icc 0 n).filter fun x ↦ g x ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩, hgj⟩
      have hp_mem : (j, g j) ∈ S := hcheck ▸ Finset.mem_image_of_mem _ hj_mem
      exact hj (Finset.mem_image.mpr ⟨(j, g j), hp_mem, rfl⟩)

end Helpers

/-! ### Projective simplex matrix and coordinate-span subspaces -/

section ProjectiveSimplex

/-- The $k \times \frac{q^k-1}{q-1}$ simplex generator matrix over `F`, whose columns are the
canonical representatives `p.rep` of `Projectivization F (Fin k → F)`. -/
noncomputable def simplexGenMatrix (F : Type*) [Field F] (k : ℕ) :
    Matrix (Fin k) (Projectivization F (Fin k → F)) F :=
  Matrix.of fun r p ↦ p.rep r

/-- Defining equation for `simplexGenMatrix`. -/
theorem simplexGenMatrix_def (F : Type*) [Field F] (k : ℕ) :
    simplexGenMatrix F k = Matrix.of fun r p ↦ p.rep r :=
  rfl

/-- Entry evaluation of `simplexGenMatrix`. -/
@[simp, grind =]
theorem simplexGenMatrix_apply (F : Type*) [Field F] (k : ℕ) (r : Fin k)
    (p : Projectivization F (Fin k → F)) :
    simplexGenMatrix F k r p = p.rep r :=
  rfl

/-- Each column `p` of `simplexGenMatrix F k` equals `p.rep`. -/
@[simp]
theorem col_simplexGenMatrix (F : Type*) [Field F] (k : ℕ)
    (p : Projectivization F (Fin k → F)) :
    (simplexGenMatrix F k).col p = p.rep := by
  ext r
  rfl

/-- If `G : Matrix (Fin k) ι F` contains all columns of `simplexGenMatrix F k` outside a proper
subspace `U < ⊤`, then the rows of `G` are linearly independent over `F`. -/
theorem linearIndependent_row_of_simplexCompl {F ι : Type*} [Field F]
    {k : ℕ} {G : Matrix (Fin k) ι F} {U : Submodule F (Fin k → F)} (hU : U ≠ ⊤)
    (hcols : ∀ p : Projectivization F (Fin k → F), p.rep ∉ U → ∃ j : ι, G.col j = p.rep) :
    LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let φ : Module.Dual F (Fin k → F) :=
    { toFun := fun x ↦ ∑ r : Fin k, a r * x r
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hvanish : ∀ v : Fin k → F, v ∉ U → φ v = 0 := by
    intro v hvU
    have hv0 : v ≠ 0 := fun h ↦ hvU (h ▸ U.zero_mem)
    let p := Projectivization.mk F v hv0
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv0
    have hpU : p.rep ∉ U := by
      intro hp_in
      apply hvU
      have h1 : (c⁻¹ : F) • p.rep ∈ U := U.smul_mem _ hp_in
      rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul] at h1
      exact h1
    obtain ⟨j, hj⟩ := hcols p hpU
    have haj : (∑ r : Fin k, a r • G.row r) j = 0 := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul] at haj
    have hjr : ∀ r : Fin k, G r j = p.rep r := fun r ↦ congrFun hj r
    simp_rw [hjr] at haj
    have hφp : φ p.rep = 0 := haj
    rw [← hc, Units.smul_def, map_smul, smul_eq_mul] at hφp
    exact (mul_eq_zero.mp hφp).resolve_left c.ne_zero
  have htop_not : ¬ (⊤ : Submodule F (Fin k → F)) ≤ U := fun h ↦ hU (top_le_iff.mp h)
  rw [IsConcreteLE.not_le_iff_exists] at htop_not
  obtain ⟨v₀, -, hv₀U⟩ := htop_not
  have hφv₀ : φ v₀ = 0 := hvanish v₀ hv₀U
  have hφ_all : ∀ x : Fin k → F, φ x = 0 := by
    intro x
    by_cases hxU : x ∈ U
    · have hsum_not : v₀ + x ∉ U := fun hmem ↦
        hv₀U (by simpa using U.sub_mem hmem hxU)
      have h1 := hvanish (v₀ + x) hsum_not
      rw [map_add, hφv₀, zero_add] at h1
      exact h1
    · exact hvanish x hxU
  intro r
  have hr := hφ_all (Pi.single r (1 : F))
  simpa [φ, Pi.single_apply] using hr

/-- Over any field `F`, the rows of `simplexGenMatrix F k` are linearly independent. -/
theorem linearIndependent_row_simplexGenMatrix (F : Type*) [Field F] (k : ℕ) :
    LinearIndependent F (simplexGenMatrix F k).row := by
  by_cases hk0 : k = 0
  · subst hk0
    exact Fintype.linearIndependent_iff.mpr fun _ _ r ↦ Fin.elim0 r
  · have hbot : (⊥ : Submodule F (Fin k → F)) ≠ ⊤ := by
      intro h
      have h1 : (1 : Fin k → F) ∈ (⊥ : Submodule F (Fin k → F)) := h ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h1
      have h0 : (1 : F) = 0 := congrFun h1 ⟨0, Nat.pos_of_ne_zero hk0⟩
      exact one_ne_zero h0
    exact linearIndependent_row_of_simplexCompl hbot fun p _ ↦ ⟨p, col_simplexGenMatrix F k p⟩

private noncomputable def projSubtypeEquiv {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (W : Submodule F V) :
    {p : Projectivization F V // p.rep ∈ W} ≃ Projectivization F W where
  toFun p := Projectivization.mk F ⟨p.1.rep, p.2⟩
    (by simpa [Subtype.ext_iff] using p.1.rep_ne_zero)
  invFun q :=
    ⟨Projectivization.map W.subtype W.subtype_injective q, by
      induction q using Projectivization.ind with
      | h w hw =>
        rw [Projectivization.map_mk]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (W.subtype w)
          (by simpa using hw)
        rw [← ha, Units.smul_def]
        exact W.smul_mem _ w.2⟩
  left_inv p := by
    ext1
    simp [Projectivization.map_mk]
  right_inv q := by
    induction q using Projectivization.ind with
    | h w hw =>
      change Projectivization.mk F
        ⟨(Projectivization.map W.subtype W.subtype_injective (Projectivization.mk F w hw)).rep,
          _⟩ _ = Projectivization.mk F w hw
      simp_rw [Projectivization.map_mk]
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (W.subtype w)
        (by simpa using hw)
      have hsub : (⟨(Projectivization.mk F (W.subtype w) (by simpa using hw)).rep,
          (by
            rw [← ha, Units.smul_def]
            exact W.smul_mem _ w.2)⟩ : W) = (a : F) • w := by
        ext1
        exact ha.symm
      simp_rw [hsub]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨a, rfl⟩

/-- The number of columns of `simplexGenMatrix F k` lying in a subspace `W` equals
`∑ a ∈ Finset.range (Module.finrank F W), Fintype.card F ^ a`. -/
theorem colMemSubspaceCount_simplexGenMatrix_eq_sum {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (simplexGenMatrix F k) W =
      ∑ a ∈ Finset.range (Module.finrank F W), Fintype.card F ^ a := by
  rw [colMemSubspaceCount_def]
  have e1 : {p : Projectivization F (Fin k → F) // (simplexGenMatrix F k).col p ∈ W} ≃
      {p : Projectivization F (Fin k → F) // p.rep ∈ W} :=
    { toFun := fun p ↦ ⟨p.1, col_simplexGenMatrix F k p.1 ▸ p.2⟩
      invFun := fun p ↦ ⟨p.1, (col_simplexGenMatrix F k p.1).symm ▸ p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (e1.trans (projSubtypeEquiv W)),
    Projectivization.card_of_finrank F W rfl, Nat.card_eq_fintype_card]

/-- Closed-form column count for `simplexGenMatrix F k` in any subspace `W`:
`colMemSubspaceCount (simplexGenMatrix F k) W = (q ^ dim W - 1) / (q - 1)`. -/
theorem colMemSubspaceCount_simplexGenMatrix {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (simplexGenMatrix F k) W =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) := by
  rw [colMemSubspaceCount_simplexGenMatrix_eq_sum,
    pow_sub_one_div_eq_sum Fintype.one_lt_card]

/-- Cardinality of `Projectivization F (Fin k → F)` as `(q ^ k - 1) / (q - 1)`. -/
theorem natCard_projectivization_fin {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    Nat.card (Projectivization F (Fin k → F)) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  have h := colMemSubspaceCount_simplexGenMatrix k (⊤ : Submodule F (Fin k → F))
  rw [colMemSubspaceCount_def, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  simpa using h

/-- Subspace of `Fin k → F` spanned by the standard basis vectors `Pi.single i 1` with `P i`. -/
def coordSpan (F : Type*) [Field F] (k : ℕ) (P : Fin k → Prop) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range fun i : {i : Fin k // P i} ↦ (Pi.single i.1 (1 : F) : Fin k → F))

/-- Defining equation for `coordSpan`. -/
theorem coordSpan_def (F : Type*) [Field F] (k : ℕ) (P : Fin k → Prop) :
    coordSpan F k P = Submodule.span F
      (Set.range fun i : {i : Fin k // P i} ↦ (Pi.single i.1 (1 : F) : Fin k → F)) :=
  rfl

/-- Membership in `coordSpan F k P`: `x ∈ coordSpan F k P` iff `x i = 0` whenever `¬ P i`. -/
@[simp, grind =]
theorem mem_coordSpan_iff {F : Type*} [Field F] {k : ℕ} {P : Fin k → Prop} {x : Fin k → F} :
    x ∈ coordSpan F k P ↔ ∀ i : Fin k, ¬ P i → x i = 0 := by
  classical
  rw [coordSpan_def]
  constructor
  · intro hx i hi
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact Pi.single_eq_of_ne (fun hij : i = j ↦ hi (hij ▸ hj)) _
  · intro hx
    have hexp : x = ∑ i : Fin k, x i • (Pi.single i (1 : F) : Fin k → F) := by
      ext j
      simp [Pi.single_apply]
    rw [hexp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : P i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hx i hi, zero_smul]
      exact Submodule.zero_mem _

/-- Dimension of `coordSpan F k P` equals `(Finset.univ.filter P).card`. -/
theorem finrank_coordSpan {F : Type*} [Field F] (k : ℕ) (P : Fin k → Prop) [DecidablePred P] :
    Module.finrank F (coordSpan F k P) = (Finset.univ.filter P).card := by
  rw [coordSpan_def]
  have hli : LinearIndependent F
      (fun i : {i : Fin k // P i} ↦ (Pi.single i.1 (1 : F) : Fin k → F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc j.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff,
      mul_ite, mul_one, mul_zero] at hj
    have hite : ∀ x : {i : Fin k // P i},
        (if (j : Fin k).1 = (x : Fin k).1 then c x else 0) = if j = x then c x else 0 := by
      intro x
      congr 1
      exact propext ⟨fun h ↦ Subtype.ext (Fin.ext h), fun h ↦ by subst h; rfl⟩
    simp_rw [hite] at hj
    simpa using hj
  rw [finrank_span_eq_card hli, Fintype.card_subtype]

/-- Intersection of two coordinate-span subspaces is the coordinate-span of the conjunction. -/
@[simp]
theorem coordSpan_inf (F : Type*) [Field F] (k : ℕ) (P Q : Fin k → Prop) :
    coordSpan F k P ⊓ coordSpan F k Q = coordSpan F k (fun i ↦ P i ∧ Q i) := by
  ext x
  simp only [Submodule.mem_inf, mem_coordSpan_iff]
  constructor
  · rintro ⟨hP, hQ⟩ i hi
    by_cases hpi : P i
    · exact hQ i fun hqi ↦ hi ⟨hpi, hqi⟩
    · exact hP i hpi
  · intro h
    exact ⟨fun i hP ↦ h i fun hpq ↦ hP hpq.1, fun i hQ ↦ h i fun hpq ↦ hQ hpq.2⟩

/-- Monotonicity of `coordSpan` with respect to pointwise implication of coordinate predicates. -/
theorem coordSpan_mono {F : Type*} [Field F] {k : ℕ} {P Q : Fin k → Prop}
    (h : ∀ i, P i → Q i) : coordSpan F k P ≤ coordSpan F k Q := by
  intro x hx
  rw [mem_coordSpan_iff] at hx ⊢
  exact fun i hQ ↦ hx i fun hP ↦ hQ (h i hP)

/-- Subspace of `Fin k → F` spanned by the first `m` standard basis vectors `e_0, ..., e_{m-1}`. -/
def coordPrefixSubspace (F : Type*) [Field F] (k m : ℕ) : Submodule F (Fin k → F) :=
  coordSpan F k (fun i ↦ i.1 < m)

/-- Defining equation for `coordPrefixSubspace`. -/
theorem coordPrefixSubspace_def (F : Type*) [Field F] (k m : ℕ) :
    coordPrefixSubspace F k m = coordSpan F k (fun i ↦ i.1 < m) :=
  rfl

/-- Membership in `coordPrefixSubspace F k m`: `x` vanishes on all coordinates `i ≥ m`. -/
@[simp, grind =]
theorem mem_coordPrefixSubspace_iff {F : Type*} [Field F] {k m : ℕ} {x : Fin k → F} :
    x ∈ coordPrefixSubspace F k m ↔ ∀ i : Fin k, m ≤ i.1 → x i = 0 := by
  rw [coordPrefixSubspace_def, mem_coordSpan_iff]
  simp only [not_lt]

/-- Dimension of `coordPrefixSubspace F k m` equals `m` whenever `m ≤ k`. -/
theorem finrank_coordPrefixSubspace {F : Type*} [Field F] {k m : ℕ} (hm : m ≤ k) :
    Module.finrank F (coordPrefixSubspace F k m) = m := by
  rw [coordPrefixSubspace_def, finrank_coordSpan]
  have hflt : (Finset.univ.filter fun i : Fin k ↦ i.1 < m) =
      Finset.univ.filter fun i : Fin k ↦ 0 ≤ i.1 ∧ i.1 < m := by
    ext i
    simp
  rw [hflt, card_filter_Ico_fin (Nat.zero_le m) hm, Nat.sub_zero]

/-- At `m = 0`, `coordPrefixSubspace F k 0 = ⊥`. -/
@[simp]
theorem coordPrefixSubspace_zero (F : Type*) [Field F] (k : ℕ) :
    coordPrefixSubspace F k 0 = ⊥ := by
  ext x
  simp only [mem_coordPrefixSubspace_iff, Nat.zero_le, forall_const, Submodule.mem_bot]
  exact funext_iff.symm

/-- At `m = k`, `coordPrefixSubspace F k k = ⊤`. -/
@[simp]
theorem coordPrefixSubspace_self (F : Type*) [Field F] (k : ℕ) :
    coordPrefixSubspace F k k = ⊤ := by
  ext x
  simp [Fin.is_lt]

/-- Monotonicity of `coordPrefixSubspace F k`. -/
theorem coordPrefixSubspace_mono (F : Type*) [Field F] (k : ℕ) :
    Monotone (coordPrefixSubspace F k) := by
  intro a b hab
  rw [coordPrefixSubspace_def, coordPrefixSubspace_def]
  exact coordSpan_mono fun i hi ↦ lt_of_lt_of_le hi hab

/-- Universal Grassmann-dimension lower bound: if `m ≤ k` and `dim W = k - r`, then
`m - r ≤ dim (coordPrefixSubspace F k m ⊓ W)`. -/
theorem finrank_inf_coordPrefixSubspace_ge {F : Type*} [Field F] {k m r : ℕ}
    (hm : m ≤ k) {W : Submodule F (Fin k → F)} (hW : Module.finrank F W = k - r) :
    m - r ≤ Module.finrank F ↥(coordPrefixSubspace F k m ⊓ W) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (coordPrefixSubspace F k m) W
  have hle_k : Module.finrank F ↥(coordPrefixSubspace F k m ⊔ W) ≤ k := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (coordPrefixSubspace F k m ⊔ W)
  rw [finrank_coordPrefixSubspace hm, hW] at hsup
  omega

/-- Upper bound `dim (U ⊓ W) - dim (U' ⊓ W) ≤ dim U - dim U'` whenever `U' ≤ U`. -/
theorem finrank_inf_sub_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {U' U : Submodule F V} (hUU' : U' ≤ U) (W : Submodule F V) :
    Module.finrank F ↥(U ⊓ W) - Module.finrank F ↥(U' ⊓ W) ≤
      Module.finrank F U - Module.finrank F U' := by
  have hinf_eq : U' ⊓ (U ⊓ W) = U' ⊓ W := by
    rw [← inf_assoc, inf_eq_left.mpr hUU']
  have hsup_le : U' ⊔ (U ⊓ W) ≤ U := sup_le hUU' inf_le_left
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U' (U ⊓ W)
  have hdim_sup : Module.finrank F ↥(U' ⊔ (U ⊓ W)) ≤ Module.finrank F U :=
    Submodule.finrank_mono hsup_le
  rw [hinf_eq] at hsup
  omega

end ProjectiveSimplex

/-! ### First modified simplex construction, column counting, and index sets -/

section ModifiedSimplex1Base

/-- Column index type for the first modified simplex code
`[S_{q,k} \ G_1, ..., S_{q,k} \ G_s, S_{q,k}, ..., S_{q,k}]`. -/
def ModifiedSimplex1Idx (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) : Type _ :=
  (Σ i : Fin s, {p : Projectivization F (Fin k → F) //
    p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))}) ⊕
  (Fin (t - s) × Projectivization F (Fin k → F))

/-- Defining equation for `ModifiedSimplex1Idx`. -/
theorem modifiedSimplex1Idx_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    ModifiedSimplex1Idx F u s t k =
      ((Σ i : Fin s, {p : Projectivization F (Fin k → F) //
        p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))}) ⊕
      (Fin (t - s) × Projectivization F (Fin k → F))) :=
  rfl

/-- Canonical equivalence unfolding `ModifiedSimplex1Idx F u s t k` into its sum-sigma blocks. -/
def modifiedSimplex1IdxEquiv (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    ModifiedSimplex1Idx F u s t k ≃
      (Σ i : Fin s, {p : Projectivization F (Fin k → F) //
        p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))}) ⊕
      (Fin (t - s) × Projectivization F (Fin k → F)) :=
  Equiv.refl _

/-- Defining equation for `modifiedSimplex1IdxEquiv`. -/
theorem modifiedSimplex1IdxEquiv_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplex1IdxEquiv F u s t k = Equiv.refl _ :=
  rfl

/-- `ModifiedSimplex1Idx F u s t k` is finite over any finite field `F`. -/
noncomputable instance instFintypeModifiedSimplex1Idx (F : Type*) [Field F] [Fintype F]
    (u : ℕ → ℕ) (s t k : ℕ) : Fintype (ModifiedSimplex1Idx F u s t k) := by
  rw [modifiedSimplex1Idx_def]
  exact Fintype.ofFinite _

/-- Generator matrix `G = [S_{q,k} \ G_1, ..., S_{q,k} \ G_s, S_{q,k}, ..., S_{q,k}]` of the first
modified simplex family. -/
noncomputable def modifiedSimplexGen1 (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    Matrix (Fin k) (ModifiedSimplex1Idx F u s t k) F :=
  Matrix.of fun r idx ↦ match modifiedSimplex1IdxEquiv F u s t k idx with
    | Sum.inl ⟨_, p⟩ => p.1.rep r
    | Sum.inr ⟨_, p⟩ => p.rep r

/-- Defining equation for `modifiedSimplexGen1`. -/
theorem modifiedSimplexGen1_def (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplexGen1 F u s t k =
      Matrix.of fun r idx ↦ match modifiedSimplex1IdxEquiv F u s t k idx with
        | Sum.inl ⟨_, p⟩ => p.1.rep r
        | Sum.inr ⟨_, p⟩ => p.rep r :=
  rfl

/-- Entry evaluation of `modifiedSimplexGen1`. -/
@[simp, grind =]
theorem modifiedSimplexGen1_apply (F : Type*) [Field F] (u : ℕ → ℕ) (s t k : ℕ)
    (r : Fin k) (idx : ModifiedSimplex1Idx F u s t k) :
    modifiedSimplexGen1 F u s t k r idx =
      match modifiedSimplex1IdxEquiv F u s t k idx with
      | Sum.inl ⟨_, p⟩ => p.1.rep r
      | Sum.inr ⟨_, p⟩ => p.rep r :=
  rfl

/-- The first modified simplex linear code generated by `modifiedSimplexGen1 F u s t k`. -/
noncomputable def modifiedSimplexCode1 (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) : LinearCode F (ModifiedSimplex1Idx F u s t k) :=
  (modifiedSimplexGen1 F u s t k).generatedBy

/-- Defining equation for `modifiedSimplexCode1`. -/
theorem modifiedSimplexCode1_def (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) :
    modifiedSimplexCode1 F u s t k = (modifiedSimplexGen1 F u s t k).generatedBy :=
  rfl

/-- `modifiedSimplexGen1 F u s t k` is a generator matrix for `modifiedSimplexCode1 F u s t k`. -/
theorem isGeneratorMatrix_modifiedSimplexGen1 (F : Type*) [Field F]
    (u : ℕ → ℕ) (s t k : ℕ) :
    (modifiedSimplexCode1 F u s t k).IsGeneratorMatrix (modifiedSimplexGen1 F u s t k) := by
  rw [modifiedSimplexCode1_def]
  exact Matrix.isGeneratorMatrix_generatedBy _

/-- Block length of `modifiedSimplexCode1 F u s t k`:
`n = t * ((q ^ k - 1) / (q - 1)) - ∑ i ∈ Finset.Icc 1 s, (q ^ u i - 1) / (q - 1)`. -/
theorem card_modifiedSimplex1Idx (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    Fintype.card (ModifiedSimplex1Idx F u s t k) =
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) -
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Fintype.card_eq_nat_card, Nat.card_congr (modifiedSimplex1IdxEquiv F u s t k),
    Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
    natCard_projectivization_fin k]
  have hterm : ∀ i : Fin s,
      Nat.card {p : Projectivization F (Fin k → F) //
        p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))} =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ u (i.1 + 1) - 1) / (Fintype.card F - 1) := by
    intro i
    let P : Projectivization F (Fin k → F) → Prop :=
      fun p ↦ p.rep ∈ coordPrefixSubspace F k (u (i.1 + 1))
    have hadd : Nat.card {p : Projectivization F (Fin k → F) // P p} +
        Nat.card {p : Projectivization F (Fin k → F) // ¬ P p} =
        Nat.card (Projectivization F (Fin k → F)) := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl P)
    have hc_in : Nat.card {p : Projectivization F (Fin k → F) // P p} =
        (Fintype.card F ^ u (i.1 + 1) - 1) / (Fintype.card F - 1) := by
      have huik : u (i.1 + 1) ≤ k := huk ▸ le_of_lt_succ hu (by have := i.2; omega) le_rfl
      have hsub := colMemSubspaceCount_simplexGenMatrix k (coordPrefixSubspace F k (u (i.1 + 1)))
      rw [colMemSubspaceCount_def, finrank_coordPrefixSubspace huik] at hsub
      simpa [P] using hsub
    have hc_all : Nat.card (Projectivization F (Fin k → F)) =
        (Fintype.card F ^ k - 1) / (Fintype.card F - 1) :=
      natCard_projectivization_fin k
    change Nat.card {p : Projectivization F (Fin k → F) // ¬ P p} = _
    omega
  simp_rw [hterm]
  rw [sum_fin_eq_sum_Icc s fun j ↦
    (Fintype.card F ^ k - 1) / (Fintype.card F - 1) -
      (Fintype.card F ^ u j - 1) / (Fintype.card F - 1)]
  have hle : ∀ i ∈ Finset.Icc 1 s,
      (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) ≤
        (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
    intro i hi
    have his : i ≤ s := (Finset.mem_Icc.mp hi).2
    exact pow_sub_one_div_mono hq (huk ▸ le_of_lt_succ hu (by omega) le_rfl)
  rw [sum_sub_eq_mul_sub _ _ _ hle, Nat.card_Icc, show s + 1 - 1 = s by omega]
  have hsum_le :
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) ≤
        s * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :=
    (Finset.sum_le_sum hle).trans (by simp)
  have hts : s * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) +
      (t - s) * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) =
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) := by
    rw [← add_mul, Nat.add_sub_of_le hst]
  omega

/-- Full row rank of `modifiedSimplexGen1 F u s t k` whenever `1 ≤ s ≤ t` and `u 1 < u (s + 1) = k`.
-/
theorem linearIndependent_row_modifiedSimplexGen1 (F : Type*) [Field F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    LinearIndependent F (modifiedSimplexGen1 F u s t k).row := by
  have hlt_k : u 1 < k := huk ▸ lt_of_lt_succ hu (by omega : 1 < s + 1) le_rfl
  have hU_ne : coordPrefixSubspace F k (u 1) ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun M : Submodule F (Fin k → F) ↦ Module.finrank F M) htop
    rw [finrank_coordPrefixSubspace hlt_k.le, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hdim
    omega
  refine linearIndependent_row_of_simplexCompl hU_ne fun p hp ↦ ?_
  let i₀ : Fin s := ⟨0, hs⟩
  refine ⟨(modifiedSimplex1IdxEquiv F u s t k).symm (Sum.inl ⟨i₀, ⟨p, hp⟩⟩), ?_⟩
  ext r
  simp [Matrix.col_apply, modifiedSimplexGen1_apply]

/-- Dimension of `modifiedSimplexCode1 F u s t k` equals `k`. -/
@[simp]
theorem finrank_modifiedSimplexCode1 (F : Type*) [Field F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    Module.finrank F (modifiedSimplexCode1 F u s t k) = k := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_modifiedSimplexGen1 F u s t k)
    (linearIndependent_row_modifiedSimplexGen1 F hs hu huk)
  simpa using h.symm

/-- Column-subspace counting formula for `modifiedSimplexGen1 F u s t k`:
`m_G(W) = t * ((q ^ dim W - 1) / (q - 1)) - ∑ i ∈ Icc 1 s, (q ^ dim (U_i ⊓ W) - 1) / (q - 1)`. -/
theorem colMemSubspaceCount_modifiedSimplexGen1 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hst : s ≤ t) (W : Submodule F (Fin k → F)) :
    colMemSubspaceCount (modifiedSimplexGen1 F u s t k) W =
      t * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) -
        ∑ i ∈ Finset.Icc 1 s,
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
            (Fintype.card F - 1) := by
  classical
  let L := Σ i : Fin s, {p : Projectivization F (Fin k → F) //
    p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))}
  let R := Fin (t - s) × Projectivization F (Fin k → F)
  let G_L : Matrix (Fin k) L F := Matrix.of fun r idx ↦ idx.2.1.rep r
  let G_R : Matrix (Fin k) R F := Matrix.of fun r idx ↦ idx.2.rep r
  have hG_eq : modifiedSimplexGen1 F u s t k =
      (Matrix.fromCols G_L G_R).submatrix id (modifiedSimplex1IdxEquiv F u s t k) := by
    ext r idx
    cases h : modifiedSimplex1IdxEquiv F u s t k idx with
    | inl a =>
      have h1 : modifiedSimplexGen1 F u s t k r idx = a.2.1.rep r := by
        rw [modifiedSimplexGen1_apply, h]
      have h2 :
          ((Matrix.fromCols G_L G_R).submatrix id (modifiedSimplex1IdxEquiv F u s t k)) r idx =
            G_L r a := by
        simp [Matrix.submatrix_apply, h]
      exact h1.trans h2.symm
    | inr b =>
      have h1 : modifiedSimplexGen1 F u s t k r idx = b.2.rep r := by
        rw [modifiedSimplexGen1_apply, h]
      have h2 :
          ((Matrix.fromCols G_L G_R).submatrix id (modifiedSimplex1IdxEquiv F u s t k)) r idx =
            G_R r b := by
        simp [Matrix.submatrix_apply, h]
      exact h1.trans h2.symm
  rw [hG_eq, colMemSubspaceCount_submatrix_equiv, colMemSubspaceCount_fromCols]
  have hR_cnt : colMemSubspaceCount G_R W =
      (t - s) * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) := by
    rw [colMemSubspaceCount_def]
    have eR : {idx : R // G_R.col idx ∈ W} ≃
        Fin (t - s) × {p : Projectivization F (Fin k → F) // (simplexGenMatrix F k).col p ∈ W} :=
      { toFun := fun idx ↦ ⟨idx.1.1, ⟨idx.1.2, by
          have hc : (simplexGenMatrix F k).col idx.1.2 = G_R.col idx.1 := by ext r; rfl
          exact hc ▸ idx.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, by
          have hc : G_R.col ⟨p.1, p.2.1⟩ = (simplexGenMatrix F k).col p.2.1 := by ext r; rfl
          exact hc ▸ p.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eR, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← colMemSubspaceCount_def, colMemSubspaceCount_simplexGenMatrix]
  have hL_cnt : colMemSubspaceCount G_L W =
      ∑ i : Fin s, ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) -
        (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W) - 1) /
          (Fintype.card F - 1)) := by
    rw [colMemSubspaceCount_def]
    have eL : {idx : L // G_L.col idx ∈ W} ≃
        Σ i : Fin s, {p : {p : Projectivization F (Fin k → F) //
          p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))} // p.1.rep ∈ W} :=
      { toFun := fun idx ↦ ⟨idx.1.1, ⟨idx.1.2, by
          have hc : idx.1.2.1.rep = G_L.col idx.1 := by ext r; rfl
          exact hc ▸ idx.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, by
          have hc : G_L.col ⟨p.1, p.2.1⟩ = p.2.1.1.rep := by ext r; rfl
          exact hc ▸ p.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eL, Nat.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let S : Set (Projectivization F (Fin k → F)) :=
      {p | p.rep ∈ coordPrefixSubspace F k (u (i.1 + 1))}
    have hsplit := colMemSubspaceCount_submatrix_subtype_add_compl (simplexGenMatrix F k) S W
    have h1 : colMemSubspaceCount ((simplexGenMatrix F k).submatrix id (Subtype.val : S → _)) W =
        (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W) - 1) /
          (Fintype.card F - 1) := by
      rw [← colMemSubspaceCount_simplexGenMatrix k (coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W),
        colMemSubspaceCount_def, colMemSubspaceCount_def]
      refine Nat.card_congr ?_
      exact
        { toFun := fun p ↦ ⟨p.1.1, by
            rw [col_simplexGenMatrix, Submodule.mem_inf]
            exact ⟨p.1.2, by convert p.2 using 1; ext r; rfl⟩⟩
          invFun := fun p ↦ ⟨⟨p.1, (Submodule.mem_inf.mp (col_simplexGenMatrix F k p.1 ▸ p.2)).1⟩,
            by
              have h2 := (Submodule.mem_inf.mp (col_simplexGenMatrix F k p.1 ▸ p.2)).2
              convert h2 using 1
              ext r
              rfl⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have h2 : colMemSubspaceCount ((simplexGenMatrix F k).submatrix id (Subtype.val : ↥Sᶜ → _)) W =
        Nat.card {p : {p : Projectivization F (Fin k → F) //
          p.rep ∉ coordPrefixSubspace F k (u (i.1 + 1))} // p.1.rep ∈ W} := by
      rw [colMemSubspaceCount_def]
      rfl
    rw [h1, h2, colMemSubspaceCount_simplexGenMatrix] at hsplit
    omega
  rw [hL_cnt, hR_cnt, sum_fin_eq_sum_Icc s fun j ↦
    (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) -
      (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u j) ⊓ W) - 1) /
        (Fintype.card F - 1)]
  have hle : ∀ i ∈ Finset.Icc 1 s,
      (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
        (Fintype.card F - 1) ≤
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) :=
    fun i _ ↦ pow_sub_one_div_mono Fintype.one_lt_card (Submodule.finrank_mono inf_le_right)
  rw [sum_sub_eq_mul_sub _ _ _ hle, Nat.card_Icc, show s + 1 - 1 = s by omega]
  have hsum_le :
      (∑ i ∈ Finset.Icc 1 s,
        (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
          (Fintype.card F - 1)) ≤
      s * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) :=
    (Finset.sum_le_sum hle).trans (by simp)
  have hts :
      s * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) +
        (t - s) * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) =
      t * ((Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1)) := by
    rw [← add_mul, Nat.add_sub_of_le hst]
  omega

/-- Cutoff index `j_r = max {0 ≤ i ≤ s | u i ≤ r}` for a threshold sequence `u`. -/
def modifiedSimplexJr (u : ℕ → ℕ) (s r : ℕ) : ℕ :=
  (Finset.Icc 0 s).sup fun i ↦ if u i ≤ r then i else 0

/-- Defining equation for `modifiedSimplexJr`. -/
theorem modifiedSimplexJr_def (u : ℕ → ℕ) (s r : ℕ) :
    modifiedSimplexJr u s r = (Finset.Icc 0 s).sup fun i ↦ if u i ≤ r then i else 0 :=
  rfl

/-- At `r = 0` when `u 0 = 0`, `modifiedSimplexJr u s 0 = 0` if `u` is strictly increasing. -/
@[simp]
theorem modifiedSimplexJr_zero {u : ℕ → ℕ} {s : ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) :
    modifiedSimplexJr u s 0 = 0 := by
  rw [modifiedSimplexJr_def]
  apply le_antisymm _ (Nat.zero_le _)
  refine Finset.sup_le fun i hi ↦ ?_
  split_ifs with h
  · by_contra hi0
    have h1 := id_le_of_lt_succ hu (by have := (Finset.mem_Icc.mp hi).2; omega : i ≤ s + 1)
    omega
  · exact le_rfl

/-- Properties of `j_r = modifiedSimplexJr u s r`: `j_r ≤ s`, `u i ≤ r` for `i ≤ j_r`, and
`r < u i` for `j_r < i ≤ s`. -/
theorem modifiedSimplexJr_spec {u : ℕ → ℕ} {s : ℕ} (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (r : ℕ) :
    let jr := modifiedSimplexJr u s r
    jr ≤ s ∧ (∀ i ≤ jr, u i ≤ r) ∧ (∀ i, jr < i → i ≤ s → r < u i) := by
  intro jr
  have h0_mem : 0 ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩
  have hle_s : jr ≤ s := by
    dsimp only [jr]
    rw [modifiedSimplexJr_def]
    refine Finset.sup_le fun i hi ↦ ?_
    split_ifs
    · exact (Finset.mem_Icc.mp hi).2
    · exact Nat.zero_le s
  have hujr : u jr ≤ r := by
    rcases Nat.eq_zero_or_pos jr with hj0 | hjpos
    · rw [hj0, hu0]
      exact Nat.zero_le r
    · dsimp only [jr] at hjpos ⊢
      rw [modifiedSimplexJr_def] at hjpos ⊢
      obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 s) ⟨0, h0_mem⟩
        (fun i ↦ if u i ≤ r then i else 0)
      split_ifs at hi_eq with h
      · rw [hi_eq]
        exact h
      · omega
  refine ⟨hle_s, fun i hij ↦ (le_of_lt_succ hu hij (by omega)).trans hujr, fun i hji his ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hi_mem : i ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨Nat.zero_le i, his⟩
  have hle_jr : (if u i ≤ r then i else 0) ≤ jr :=
    Finset.le_sup (f := fun j ↦ if u j ≤ r then j else 0) hi_mem
  rw [ite_eq_left hnot] at hle_jr
  omega

/-- Computable index set `Z(q, m_{r,j})` parametrizing flag intersection dimensions for the first
modified simplex code family. -/
def modifiedSimplex1Z (q s t k r j : ℕ) (u : ℕ → ℕ) : Finset (Fin s → ℕ) :=
  ((Finset.univ : Finset (Fin s → Fin (k + 1))).image fun v i ↦ (v i).1).filter
    fun v ↦
      (∀ i : Fin s,
        extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
        extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤
          u (i.1 + 1) - u i.1) ∧
      (∀ i : Fin s,
        max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) +
          ∑ i : Fin s, (q ^ v i - 1) / (q - 1) =
        j + ∑ i : Fin s, (q ^ u (i.1 + 1) - 1) / (q - 1)

/-- Defining equation for `modifiedSimplex1Z`. -/
theorem modifiedSimplex1Z_def (q s t k r j : ℕ) (u : ℕ → ℕ) :
    modifiedSimplex1Z q s t k r j u =
      ((Finset.univ : Finset (Fin s → Fin (k + 1))).image fun v i ↦ (v i).1).filter
        fun v ↦
          (∀ i : Fin s,
            extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
            extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤
              u (i.1 + 1) - u i.1) ∧
          (∀ i : Fin s,
            max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
          t * ((q ^ k - q ^ (k - r)) / (q - 1)) +
              ∑ i : Fin s, (q ^ v i - 1) / (q - 1) =
            j + ∑ i : Fin s, (q ^ u (i.1 + 1) - 1) / (q - 1) :=
  rfl

/-- Membership characterization for `modifiedSimplex1Z`. -/
@[simp]
theorem mem_modifiedSimplex1Z (q s t k r j : ℕ) (u : ℕ → ℕ) (v : Fin s → ℕ) :
    v ∈ modifiedSimplex1Z q s t k r j u ↔
      (∀ i : Fin s,
        extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
        extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤
          u (i.1 + 1) - u i.1) ∧
      (∀ i : Fin s,
        max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) +
          ∑ i : Fin s, (q ^ v i - 1) / (q - 1) =
        j + ∑ i : Fin s, (q ^ u (i.1 + 1) - 1) / (q - 1) := by
  rw [modifiedSimplex1Z_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i ↦ ⟨v i, ?_⟩, Finset.mem_univ _, rfl⟩, h1, h2, h3⟩
    have hle := (h2 i).2
    omega

/-- Computable $r$-subcode support weight distribution formula for the first modified simplex code
family. -/
def modifiedSimplex1SSWD (q s t k r j : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ v ∈ modifiedSimplex1Z q s t k r j u,
    ∏ i ∈ Finset.Icc 1 (s + 1),
      q ^ ((u (i - 1) - extendSeq s (k - r) v (i - 1)) *
        (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))) *
        qBinom q (u i - u (i - 1))
          (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))

/-- Defining equation for `modifiedSimplex1SSWD`. -/
theorem modifiedSimplex1SSWD_def (q s t k r j : ℕ) (u : ℕ → ℕ) :
    modifiedSimplex1SSWD q s t k r j u =
      ∑ v ∈ modifiedSimplex1Z q s t k r j u,
        ∏ i ∈ Finset.Icc 1 (s + 1),
          q ^ ((u (i - 1) - extendSeq s (k - r) v (i - 1)) *
            (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))) *
            qBinom q (u i - u (i - 1))
              (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1)) :=
  rfl

end ModifiedSimplex1Base

end Papers.arxiv_2408_10005

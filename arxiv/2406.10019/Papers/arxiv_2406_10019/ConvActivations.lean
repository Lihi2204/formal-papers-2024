module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_10019.Defs
public import Papers.arxiv_2406_10019.OrthogonalConv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group-Preserving Activation Functions and Paired Channel Shuffle

This module formalizes the `MaxMin` and `MaxMinPermuted` activations, their norm-preservation and
1-Lipschitz properties, group preservation versus group mixing, paired-permutation commutation,
and 1-Lipschitzness of the $\mathcal{GS}$ orthogonal convolutional block for `arXiv:2406.10019v1`.

## Main declarations

- `Papers.«arxiv-2406.10019».maxMin`, `Papers.«arxiv-2406.10019».maxMinPermuted`:
  half-split and adjacent-pair `MaxMin` channel activations on `ConvTensor (2 * m) h w`.
- `Papers.«arxiv-2406.10019».maxMin_norm_sq_eq`, `Papers.«arxiv-2406.10019».maxMin_one_lipschitz`,
  `Papers.«arxiv-2406.10019».maxMinPermuted_norm_sq_eq`,
  `Papers.«arxiv-2406.10019».maxMinPermuted_one_lipschitz`:
  squared $\ell_2$ norm preservation and 1-Lipschitz bounds for both activations.
- `Papers.«arxiv-2406.10019».groupSlice_maxMinPermuted`,
  `Papers.«arxiv-2406.10019».maxMinPermuted_respects_groups`,
  `Papers.«arxiv-2406.10019».maxMin_mixes_groups_witness`:
  groupwise equivariance of `maxMinPermuted` versus cross-group mixing of `maxMin`.
- `Papers.«arxiv-2406.10019».pairedPerm_even_pair`,
  `Papers.«arxiv-2406.10019».pairedPerm_symm_even_pair`,
  `Papers.«arxiv-2406.10019».chShuffle_pairedPerm_commute_maxMinPermuted`:
  adjacent-pair preservation of `pairedPerm` and commutation of `chShuffle` with `maxMinPermuted`.
- `Papers.«arxiv-2406.10019».gsSocBlock`, `Papers.«arxiv-2406.10019».gsSocBlock_norm_sq_eq`,
  `Papers.«arxiv-2406.10019».gsSocBlock_one_lipschitz`:
  1-Lipschitzness and norm preservation of a $\mathcal{GS}$ orthogonal convolutional block with
  `maxMinPermuted`.

## Source correspondence

- Appendix F (`\label{appendix:gs_soc}`, `arxiv.tex:797-878`):
  - Standard `MaxMin` (`arxiv.tex:804-813`): `maxMin`, `maxMin_norm_sq_eq`, `maxMin_one_lipschitz`,
    `maxMin_mixes_groups_witness`.
  - Modified `MaxMinPermuted` (`arxiv.tex:815-828`): `maxMinPermuted`,
    `maxMinPermuted_norm_sq_eq`, `maxMinPermuted_one_lipschitz`, `groupSlice_maxMinPermuted`,
    `maxMinPermuted_respects_groups`.
  - Paired channel shuffle (`arxiv.tex:830-836`): `pairedPerm_even_pair`,
    `pairedPerm_symm_even_pair`, `chShuffle_pairedPerm_commute_maxMinPermuted`.
  - $\mathcal{GS}$-SOC block (`tab:paired`, `arxiv.tex:841-877`): `gsSocBlock`,
    `gsSocBlock_norm_sq_eq`, `gsSocBlock_one_lipschitz`, `gsSocBlock_paired_one_lipschitz`.
-/

public section

namespace Papers.arxiv_2406_10019

/-! ### `MaxMin` and `MaxMinPermuted` Activations -/

section Activations

/-- Standard `MaxMin` activation pairing channel `i` (`i < m`) with channel `i + m`. -/
def maxMin {m h w : ℕ} (X : ConvTensor (2 * m) h w) : ConvTensor (2 * m) h w :=
  fun i y x ↦
    if hi : i.1 < m then
      max (X ⟨i.1, by omega⟩ y x) (X ⟨i.1 + m, by omega⟩ y x)
    else
      min (X ⟨i.1 - m, by omega⟩ y x) (X ⟨i.1, by omega⟩ y x)

theorem maxMin_def {m h w : ℕ} (X : ConvTensor (2 * m) h w) :
    maxMin X = fun i y x ↦
      if hi : i.1 < m then
        max (X ⟨i.1, by omega⟩ y x) (X ⟨i.1 + m, by omega⟩ y x)
      else
        min (X ⟨i.1 - m, by omega⟩ y x) (X ⟨i.1, by omega⟩ y x) := by rfl

@[simp]
theorem maxMin_apply {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (i : Fin (2 * m)) (y : Fin h) (x : Fin w) :
    maxMin X i y x =
      if hi : i.1 < m then
        max (X ⟨i.1, by omega⟩ y x) (X ⟨i.1 + m, by omega⟩ y x)
      else
        min (X ⟨i.1 - m, by omega⟩ y x) (X ⟨i.1, by omega⟩ y x) := by rfl

theorem maxMin_apply_lt {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (j : Fin m) (y : Fin h) (x : Fin w) :
    maxMin X ⟨j.1, by omega⟩ y x =
      max (X ⟨j.1, by omega⟩ y x) (X ⟨j.1 + m, by omega⟩ y x) := by
  rw [maxMin_apply, dite_eq_left_of_eq_true (eq_true j.2)]

theorem maxMin_apply_add {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (j : Fin m) (y : Fin h) (x : Fin w) :
    maxMin X ⟨j.1 + m, by omega⟩ y x =
      min (X ⟨j.1, by omega⟩ y x) (X ⟨j.1 + m, by omega⟩ y x) := by
  rw [maxMin_apply, dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
  congr 1; exact congrArg (fun idx ↦ X idx y x) (Fin.ext (by dsimp; omega))

/-- Group-preserving `MaxMinPermuted` activation pairing adjacent channels `2*j` and `2*j+1`. -/
def maxMinPermuted {m h w : ℕ} (X : ConvTensor (2 * m) h w) : ConvTensor (2 * m) h w :=
  fun i y x ↦
    if i.1 % 2 = 0 then
      max (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x)
    else
      min (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x)

theorem maxMinPermuted_def {m h w : ℕ} (X : ConvTensor (2 * m) h w) :
    maxMinPermuted X = fun i y x ↦
      if i.1 % 2 = 0 then
        max (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x)
      else
        min (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x) := by rfl

@[simp]
theorem maxMinPermuted_apply {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (i : Fin (2 * m)) (y : Fin h) (x : Fin w) :
    maxMinPermuted X i y x =
      if i.1 % 2 = 0 then
        max (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x)
      else
        min (X ⟨2 * (i.1 / 2), by omega⟩ y x) (X ⟨2 * (i.1 / 2) + 1, by omega⟩ y x) := by rfl

theorem maxMinPermuted_apply_even {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (j : Fin m) (y : Fin h) (x : Fin w) :
    maxMinPermuted X ⟨2 * j.1, by omega⟩ y x =
      max (X ⟨2 * j.1, by omega⟩ y x) (X ⟨2 * j.1 + 1, by omega⟩ y x) := by
  rw [maxMinPermuted_apply]
  split_ifs with h
  · congr 1 <;> exact congrArg (fun idx ↦ X idx y x) (Fin.ext (by dsimp; omega))
  · exfalso; dsimp at h; omega

theorem maxMinPermuted_apply_odd {m h w : ℕ} (X : ConvTensor (2 * m) h w)
    (j : Fin m) (y : Fin h) (x : Fin w) :
    maxMinPermuted X ⟨2 * j.1 + 1, by omega⟩ y x =
      min (X ⟨2 * j.1, by omega⟩ y x) (X ⟨2 * j.1 + 1, by omega⟩ y x) := by
  rw [maxMinPermuted_apply]
  split_ifs with h
  · exfalso; dsimp at h; omega
  · congr 1 <;> exact congrArg (fun idx ↦ X idx y x) (Fin.ext (by dsimp; omega))

end Activations

/-! ### Norm Preservation and 1-Lipschitz Properties -/

section NormAndLipschitz

private lemma max_min_sq_add_sq (a b : ℝ) :
    max a b ^ 2 + min a b ^ 2 = a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · simp [h, add_comm]
  · simp [h]

private lemma max_min_sub_sq_le (a₁ b₁ a₂ b₂ : ℝ) :
    (max a₁ b₁ - max a₂ b₂) ^ 2 + (min a₁ b₁ - min a₂ b₂) ^ 2 ≤
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rcases le_total a₁ b₁ with h₁ | h₁ <;> rcases le_total a₂ b₂ with h₂ | h₂
  · simp [max_eq_right h₁, min_eq_left h₁, max_eq_right h₂, min_eq_left h₂, add_comm]
  · simp only [max_eq_right h₁, min_eq_left h₁, max_eq_left h₂, min_eq_right h₂]
    nlinarith
  · simp only [max_eq_left h₁, min_eq_right h₁, max_eq_right h₂, min_eq_left h₂]
    nlinarith
  · simp [max_eq_left h₁, min_eq_right h₁, max_eq_left h₂, min_eq_right h₂]

private lemma sum_fin_two_mul_half {m : ℕ} (f : Fin (2 * m) → ℝ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ j : Fin m, (f ⟨j.1, by omega⟩ + f ⟨j.1 + m, by omega⟩) := by
  rw [← (blockProdEquiv 2 m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  congr 1
  · exact congrArg f (Fin.ext (by simp [blockProdEquiv_apply_val]))
  · exact congrArg f (Fin.ext (by simp [blockProdEquiv_apply_val]; ring))

private lemma sum_fin_two_mul_pairs {m : ℕ} (f : Fin (2 * m) → ℝ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin 2 × Fin m ≃ Fin (2 * m) := (blockProdEquiv m 2).trans (finCongr (mul_comm m 2))
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  congr 1 <;> exact congrArg f (Fin.ext (by simp [e, blockProdEquiv_apply_val]; ring))

private lemma sum_channels_swap {c h w : ℕ} (f : Fin c → Fin h → Fin w → ℝ) :
    (∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, f i y x) =
      ∑ y : Fin h, ∑ x : Fin w, ∑ i : Fin c, f i y x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

/-- Standard `maxMin` preserves the squared tensor $\ell_2$ norm. -/
theorem maxMin_norm_sq_eq {m h w : ℕ} (X : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (maxMin X i y x) ^ 2 =
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [sum_channels_swap, sum_channels_swap (fun i y x ↦ (X i y x) ^ 2)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_fin_two_mul_half, sum_fin_two_mul_half]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [maxMin_apply_lt, maxMin_apply_add, max_min_sq_add_sq]

/-- Standard `maxMin` is `1`-Lipschitz in the squared $\ell_2$ norm. -/
theorem maxMin_one_lipschitz {m h w : ℕ} (X₁ X₂ : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (maxMin X₁ i y x - maxMin X₂ i y x) ^ 2 ≤
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 := by
  rw [sum_channels_swap, sum_channels_swap (fun i y x ↦ (X₁ i y x - X₂ i y x) ^ 2)]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
  rw [sum_fin_two_mul_half, sum_fin_two_mul_half]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [maxMin_apply_lt, maxMin_apply_lt, maxMin_apply_add, maxMin_apply_add]
  exact max_min_sub_sq_le _ _ _ _

/-- `maxMinPermuted` preserves the squared tensor $\ell_2$ norm. -/
theorem maxMinPermuted_norm_sq_eq {m h w : ℕ} (X : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (maxMinPermuted X i y x) ^ 2 =
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [sum_channels_swap, sum_channels_swap (fun i y x ↦ (X i y x) ^ 2)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_fin_two_mul_pairs, sum_fin_two_mul_pairs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [maxMinPermuted_apply_even, maxMinPermuted_apply_odd, max_min_sq_add_sq]

/-- `maxMinPermuted` is `1`-Lipschitz in the squared $\ell_2$ norm. -/
theorem maxMinPermuted_one_lipschitz {m h w : ℕ} (X₁ X₂ : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w,
        (maxMinPermuted X₁ i y x - maxMinPermuted X₂ i y x) ^ 2 ≤
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 := by
  rw [sum_channels_swap, sum_channels_swap (fun i y x ↦ (X₁ i y x - X₂ i y x) ^ 2)]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
  rw [sum_fin_two_mul_pairs, sum_fin_two_mul_pairs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [maxMinPermuted_apply_even, maxMinPermuted_apply_even, maxMinPermuted_apply_odd,
    maxMinPermuted_apply_odd]
  exact max_min_sub_sq_le _ _ _ _

end NormAndLipschitz

/-! ### Group Preservation of `maxMinPermuted` vs Group Mixing of `maxMin` -/

section GroupPreservation

/-- For `k` groups of even size `2 * q`, `maxMinPermuted` acts groupwise on each `groupSlice`. -/
theorem groupSlice_maxMinPermuted {k q h w : ℕ} (X : ConvTensor (k * (2 * q)) h w)
    (blk : Fin k) :
    groupSlice (castTensor (Nat.mul_left_comm k 2 q).symm
        (maxMinPermuted (castTensor (Nat.mul_left_comm k 2 q) X))) blk =
      maxMinPermuted (groupSlice X blk) := by
  ext loc y x
  rw [groupSlice_apply, castTensor_apply, maxMinPermuted_apply, maxMinPermuted_apply,
    groupSlice_apply]
  have hval : (Fin.cast (Nat.mul_left_comm k 2 q) (blockProdEquiv k (2 * q) (loc, blk))).1 =
      blk.1 * (2 * q) + loc.1 := by simp [blockProdEquiv_apply_val]
  have hpar : (Fin.cast (Nat.mul_left_comm k 2 q)
        (blockProdEquiv k (2 * q) (loc, blk))).1 % 2 = loc.1 % 2 := by
    rw [hval, show blk.1 * (2 * q) + loc.1 = 2 * (blk.1 * q) + loc.1 by ring, Nat.mul_add_mod]
  have hhalf : 2 * ((blk.1 * (2 * q) + loc.1) / 2) = blk.1 * (2 * q) + 2 * (loc.1 / 2) := by
    rw [show blk.1 * (2 * q) + loc.1 = 2 * (blk.1 * q) + loc.1 by ring,
      Nat.mul_add_div (by decide : 0 < 2)]
    ring
  simp only [hpar, castTensor_apply, groupSlice_apply]
  split_ifs
  · congr 1 <;> exact congrArg (fun idx ↦ X idx y x) (Fin.ext (by
      simp only [Fin.val_cast, blockProdEquiv_apply_val]
      linarith))
  · congr 1 <;> exact congrArg (fun idx ↦ X idx y x) (Fin.ext (by
      simp only [Fin.val_cast, blockProdEquiv_apply_val]
      linarith))

/-- `maxMinPermuted` preserves group locality: output group `blk` depends only on input group
`blk`. -/
theorem maxMinPermuted_respects_groups {k q h w : ℕ}
    (X₁ X₂ : ConvTensor (k * (2 * q)) h w) (blk : Fin k)
    (heq : groupSlice X₁ blk = groupSlice X₂ blk) :
    groupSlice (castTensor (Nat.mul_left_comm k 2 q).symm
        (maxMinPermuted (castTensor (Nat.mul_left_comm k 2 q) X₁))) blk =
      groupSlice (castTensor (Nat.mul_left_comm k 2 q).symm
        (maxMinPermuted (castTensor (Nat.mul_left_comm k 2 q) X₂))) blk := by
  rw [groupSlice_maxMinPermuted, groupSlice_maxMinPermuted, heq]

/-- Witness for `k = 2, m = 2` (4 channels = 2 groups of size 2) showing that standard `maxMin`
mixes information across channel groups: two tensors agreeing on group `0` produce distinct
outputs in group `0`. -/
theorem maxMin_mixes_groups_witness :
    ∃ (X₁ X₂ : ConvTensor (2 * 2) 1 1),
      groupSlice X₁ (0 : Fin 2) = groupSlice X₂ (0 : Fin 2) ∧
      groupSlice (maxMin X₁) (0 : Fin 2) ≠ groupSlice (maxMin X₂) (0 : Fin 2) := by
  let X₁ : ConvTensor (2 * 2) 1 1 := fun _ _ _ ↦ 0
  let X₂ : ConvTensor (2 * 2) 1 1 := fun i _ _ ↦ if i.1 = 2 then 1 else 0
  refine ⟨X₁, X₂, ?_, ?_⟩
  · ext loc y x
    have hloc : (blockProdEquiv 2 2 (loc, (0 : Fin 2))).1 < 2 := by
      rw [blockProdEquiv_apply_val, Fin.val_zero, zero_mul, zero_add]
      exact loc.2
    simp [X₁, X₂, groupSlice_apply, show (blockProdEquiv 2 2 (loc, (0 : Fin 2))).1 ≠ 2 by omega]
  · intro h
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    have hb0 : blockProdEquiv 2 2 (0, (0 : Fin 2)) = (0 : Fin (2 * 2)) := by
      ext; rw [blockProdEquiv_apply_val]; rfl
    rw [groupSlice_apply, groupSlice_apply, hb0] at h0
    have h1 : maxMin X₁ 0 0 0 = 0 := by simp [X₁, maxMin]
    have h2 : maxMin X₂ 0 0 0 = 1 := by simp [X₂, maxMin]
    linarith

end GroupPreservation

/-! ### `pairedPerm` Pair Preservation, Commutation, and $\mathcal{GS}$-SOC 1-Lipschitzness -/

section PairedPermAndGSSOC

/-- `pairedPerm` sends every adjacent channel pair `(2*j, 2*j+1)` to an adjacent pair
`(2*j', 2*j'+1)`. -/
theorem pairedPerm_even_pair {k q : ℕ} (hk : 0 < k) (hdvd : 2 * k ∣ 2 * (k * q))
    (j : Fin (k * q)) :
    ∃ j' : Fin (k * q),
      (pairedPerm k (2 * (k * q)) hk hdvd ⟨2 * j.1, by omega⟩).1 = 2 * j'.1 ∧
      (pairedPerm k (2 * (k * q)) hk hdvd ⟨2 * j.1 + 1, by omega⟩).1 = 2 * j'.1 + 1 := by
  have hnk : 2 * (k * q) / k = 2 * q := by
    rw [← mul_assoc, mul_comm 2 k, mul_assoc, Nat.mul_div_right _ hk]
  have hmod : j.1 % k < k := Nat.mod_lt _ hk
  have hdiv : j.1 / k < q := Nat.div_lt_of_lt_mul j.2
  refine ⟨⟨j.1 % k * q + j.1 / k, by nlinarith⟩, ?_, ?_⟩
  · rw [pairedPerm_apply_val, hnk]
    dsimp only
    have h1 : 2 * j.1 / 2 = j.1 := by omega
    have h2 : 2 * j.1 / (2 * k) = j.1 / k := by
      rw [← Nat.div_div_eq_div_mul, h1]
    have h3 : 2 * j.1 % 2 = 0 := by omega
    rw [h1, h2, h3]; ring
  · rw [pairedPerm_apply_val, hnk]
    dsimp only
    have h1 : (2 * j.1 + 1) / 2 = j.1 := by omega
    have h2 : (2 * j.1 + 1) / (2 * k) = j.1 / k := by
      rw [← Nat.div_div_eq_div_mul, h1]
    have h3 : (2 * j.1 + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]; ring

/-- The inverse of `pairedPerm` also preserves every adjacent channel pair `(2*i, 2*i+1)`. -/
theorem pairedPerm_symm_even_pair {k q : ℕ} (hk : 0 < k) (hdvd : 2 * k ∣ 2 * (k * q))
    (i : Fin (k * q)) :
    ∃ i' : Fin (k * q),
      ((pairedPerm k (2 * (k * q)) hk hdvd)⁻¹ ⟨2 * i.1, by omega⟩).1 = 2 * i'.1 ∧
      ((pairedPerm k (2 * (k * q)) hk hdvd)⁻¹ ⟨2 * i.1 + 1, by omega⟩).1 = 2 * i'.1 + 1 := by
  let σ := pairedPerm k (2 * (k * q)) hk hdvd
  let a := σ⁻¹ ⟨2 * i.1, by omega⟩
  let j : Fin (k * q) := ⟨a.1 / 2, by omega⟩
  rcases pairedPerm_even_pair hk hdvd j with ⟨j', h0, h1⟩
  have ha_even : a.1 % 2 = 0 := by
    by_contra hodd
    have ha_eq : a = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hσa : σ a = ⟨2 * i.1, by omega⟩ := Equiv.apply_symm_apply σ _
    rw [ha_eq] at hσa
    have hv := congrArg Fin.val hσa
    rw [h1] at hv
    dsimp at hv
    omega
  have ha_eq : a = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
  have hσa : σ a = ⟨2 * i.1, by omega⟩ := Equiv.apply_symm_apply σ _
  rw [ha_eq] at hσa
  have hj' : j'.1 = i.1 := by
    have hv := congrArg Fin.val hσa
    rw [h0] at hv
    dsimp at hv
    omega
  have hσ_odd : σ ⟨2 * j.1 + 1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ :=
    Fin.ext (by rw [h1, hj'])
  have hinv_odd : σ⁻¹ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ := by
    rw [← hσ_odd]
    exact Equiv.symm_apply_apply σ _
  refine ⟨j, ?_, ?_⟩
  · change a.1 = 2 * j.1; rw [ha_eq]
  · change (σ⁻¹ ⟨2 * i.1 + 1, by omega⟩).1 = 2 * j.1 + 1; rw [hinv_odd]

/-- Channel shuffle by `pairedPerm` commutes with `maxMinPermuted`. -/
theorem chShuffle_pairedPerm_commute_maxMinPermuted {k q h w : ℕ}
    (hk : 0 < k) (hdvd : 2 * k ∣ 2 * (k * q)) (X : ConvTensor (2 * (k * q)) h w) :
    chShuffle (pairedPerm k (2 * (k * q)) hk hdvd) (maxMinPermuted X) =
      maxMinPermuted (chShuffle (pairedPerm k (2 * (k * q)) hk hdvd) X) := by
  ext c y x
  let σ := pairedPerm k (2 * (k * q)) hk hdvd
  let i : Fin (k * q) := ⟨c.1 / 2, by omega⟩
  rcases pairedPerm_symm_even_pair hk hdvd i with ⟨i', h0, h1⟩
  have hσ0 : σ⁻¹ ⟨2 * i.1, by omega⟩ = ⟨2 * i'.1, by omega⟩ := Fin.ext h0
  have hσ1 : σ⁻¹ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i'.1 + 1, by omega⟩ := Fin.ext h1
  by_cases hc : c.1 % 2 = 0
  · have hc_eq : c = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hc_eq, chShuffle_apply, show σ⁻¹ ⟨2 * i.1, by omega⟩ = ⟨2 * i'.1, by omega⟩ from hσ0,
      maxMinPermuted_apply_even, maxMinPermuted_apply_even, chShuffle_apply, chShuffle_apply,
      hσ0, hσ1]
  · have hc_eq : c = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hc_eq, chShuffle_apply,
      show σ⁻¹ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i'.1 + 1, by omega⟩ from hσ1,
      maxMinPermuted_apply_odd, maxMinPermuted_apply_odd, chShuffle_apply, chShuffle_apply,
      hσ0, hσ1]

/-- A $\mathcal{GS}$-SOC convolutional block combining a two-layer $\mathcal{GS}$ orthogonal
convolution `gsExpConvLayer` with `maxMinPermuted`. -/
noncomputable def gsSocBlock {m k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : 2 * m = k₁ * g₁) (h₂ : 2 * m = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin (2 * m)))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin (2 * m)))
    (X : ConvTensor (2 * m) h w) : ConvTensor (2 * m) h w :=
  maxMinPermuted (gsExpConvLayer h₁ h₂
    (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
    (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X)

theorem gsSocBlock_def {m k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : 2 * m = k₁ * g₁) (h₂ : 2 * m = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin (2 * m)))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin (2 * m)))
    (X : ConvTensor (2 * m) h w) :
    gsSocBlock h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X =
      maxMinPermuted (gsExpConvLayer h₁ h₂
        (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
        (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X) := by rfl

/-- The $\mathcal{GS}$-SOC block preserves the squared tensor $\ell_2$ norm. -/
theorem gsSocBlock_norm_sq_eq {m k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : 2 * m = k₁ * g₁) (h₂ : 2 * m = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin (2 * m)))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin (2 * m)))
    (X : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w,
        (gsSocBlock h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X i y x) ^ 2 =
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [gsSocBlock_def, maxMinPermuted_norm_sq_eq, gsExpConvLayer_norm_sq_eq]

/-- The $\mathcal{GS}$-SOC block is `1`-Lipschitz in the squared $\ell_2$ norm. -/
theorem gsSocBlock_one_lipschitz {m k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : 2 * m = k₁ * g₁) (h₂ : 2 * m = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin (2 * m)))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin (2 * m)))
    (X₁ X₂ : ConvTensor (2 * m) h w) :
    ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w,
        (gsSocBlock h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X₁ i y x -
          gsSocBlock h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X₂ i y x) ^ 2 ≤
      ∑ i : Fin (2 * m), ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 :=
  (maxMinPermuted_one_lipschitz _ _).trans_eq
    (gsExpConvLayer_one_lipschitz h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X₁ X₂)

/-- Specialization of `gsSocBlock_one_lipschitz` using paired channel shuffle `pairedPerm` for
both shuffles. -/
theorem gsSocBlock_paired_one_lipschitz {k q p₁ q₁ p₂ q₂ h w : ℕ}
    (hk : 0 < k) (hdvd : 2 * k ∣ 2 * (k * q))
    (Ms₂ : Fin k → ConvKernel (2 * q) (2 * q) (2 * p₂ + 1) (2 * q₂ + 1))
    (Ms₁ : Fin k → ConvKernel (2 * q) (2 * q) (2 * p₁ + 1) (2 * q₁ + 1))
    (X₁ X₂ : ConvTensor (2 * (k * q)) h w) :
    ∑ i : Fin (2 * (k * q)), ∑ y : Fin h, ∑ x : Fin w,
        (gsSocBlock (Nat.mul_left_comm 2 k q) (Nat.mul_left_comm 2 k q)
          Ms₂ (pairedPerm k (2 * (k * q)) hk hdvd)
          Ms₁ (pairedPerm k (2 * (k * q)) hk hdvd) X₁ i y x -
          gsSocBlock (Nat.mul_left_comm 2 k q) (Nat.mul_left_comm 2 k q)
            Ms₂ (pairedPerm k (2 * (k * q)) hk hdvd)
            Ms₁ (pairedPerm k (2 * (k * q)) hk hdvd) X₂ i y x) ^ 2 ≤
      ∑ i : Fin (2 * (k * q)), ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 :=
  gsSocBlock_one_lipschitz (Nat.mul_left_comm 2 k q) (Nat.mul_left_comm 2 k q)
    Ms₂ (pairedPerm k (2 * (k * q)) hk hdvd)
    Ms₁ (pairedPerm k (2 * (k * q)) hk hdvd) X₁ X₂

end PairedPermAndGSSOC

end Papers.arxiv_2406_10019

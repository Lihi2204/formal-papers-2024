module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v2),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_11232.HierarchyDefs

import Papers.arxiv_2408_11232.KneserConsequences
import Papers.arxiv_2408_11232.TrigEleven

/-!
# Strict Cosine Slice Bound for Large Sum-Free Subsets of $\mathbb{F}_{11}^n$

This module formalizes the $p = 11$ combinatorial-analytic cosine bound in Section 4 of Christian
Reiher and Sofia Zotova, *Large sum-free sets in finite vector spaces I* (`arXiv:2408.11232v2`).

Given $n \ge 2$ and a sum-free subset
$A = \bigsqcup_{k \in \mathbb{F}_{11}} \{k\} \times A_k \subseteq \mathbb{F}_{11}^n$ of size
$|A| \ge 3 \cdot 11^{n-1}$ such that at most two of the coordinate fibers
$A_0, \dots, A_{10} \subseteq \mathbb{F}_{11}^{n-1}$ are empty, we establish:

1. **Pairwise and triple fiber-density bounds**:
   Whenever $i, j \in \mathbb{F}_{11}$ are distinct and nonzero, sumset pigeonhole covering forces
   $|A_i| + |A_j| \le 11^{n-1}$ (otherwise $A_{i+j} = A_{i-j} = A_{j-i} = \varnothing$ yields three
   distinct empty fibers); if additionally $i + j \ne 0$, Kneser's disjoint-sumset bound yields
   $|A_i| + |A_j| + |A_{i+j}| \le 12 \cdot 11^{n-2}$.
2. **Strict cosine slice inequality**:
   Combining the symmetric pair inequalities on $\beta_k = \alpha_k + \alpha_{-k}$ ($1 \le k \le 5$)
   with rational cosine approximations, linear-programming bounds, and the odd-prime difference-set
   covering lemma applied to $(A_4, A_5, A_9)$ and $(A_7, A_6, A_2)$ proves the strict upper bound
   $$\sum_{k=1}^{10} \left(1 - \cos \frac{2 k \pi}{11}\right) |A_k| < \frac{11 |A|}{8},$$
   stated both for explicit fiber families assembled via `ZMod.headTailLinearEquiv` and directly for
   subsets $A \subseteq \mathrm{Fin}\,n \to \mathrm{ZMod}\,11$.

## Main declarations

* `ZMod.ncard_fiber_add_ncard_fiber_le_of_empty_le_two`,
  `ZMod.ncard_slice_add_ncard_slice_le_of_empty_le_two`: pairwise fiber bound
  $|A_i| + |A_j| \le 11^{n-1}$ for distinct nonzero $i, j \in \mathbb{F}_{11}$ when at most two
  fibers are empty.
* `ZMod.ncard_fiber_add_three_le_of_empty_le_two`,
  `ZMod.ncard_slice_add_three_le_of_empty_le_two`: triple fiber bound
  $|A_i| + |A_j| + |A_{i+j}| \le 12 \cdot 11^{n-2}$ when additionally $i + j \ne 0$ and $n \ge 2$.
* `ZMod.sum_Icc_one_sub_cos_mul_ncard_fiber_lt_eleven_div_eight`: strict cosine slice inequality for
  an explicit family `A_fiber : ZMod 11 → Set (Fin (n - 1) → ZMod 11)`.
* `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight`,
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_of_not_nonempty_le_two`,
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_of_nine_le_nonempty`: direct subset forms of the strict
  cosine slice inequality on `A : Set (Fin n → ZMod 11)`.
* `ZMod.exists_sumFree_fin_two_eleven_cosine_bound`: concrete witness in `Fin 2 → ZMod 11` with
  zero empty fibers and cardinality $44 \ge 33$ verifying joint non-vacuity of all hypotheses.

## Source correspondence

Formalizes the $p = 11$ cosine slice bound at the end of Section 4 (lines 1203--1375) of Christian
Reiher and Sofia Zotova, *Large sum-free sets in finite vector spaces I*, `arXiv:2408.11232v2`:

* `\label{nvmifempty}` (Claim 4.7, lines 1223--1237):
  `ZMod.ncard_fiber_add_ncard_fiber_le_of_empty_le_two`,
  `ZMod.ncard_fiber_add_three_le_of_empty_le_two`,
  `ZMod.ncard_slice_add_ncard_slice_le_of_empty_le_two`,
  `ZMod.ncard_slice_add_three_le_of_empty_le_two`.
* `\label{prop:24}` (Proposition 4.6, including `\label{eq:1125}`, and `\label{eq:1424}`, lines
  1203--1375):
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_fiber_lt_eleven_div_eight`,
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight`,
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_of_not_nonempty_le_two`,
  `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_of_nine_le_nonempty`.
-/

public section

namespace Papers.arxiv_2408_11232

open scoped BigOperators Finset Pointwise

namespace ZMod

/-! ### 1. Coordinate fiber extraction and sum-disjointness helpers -/

private def coordSlice {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    Set (Fin (n - 1) → ZMod p) :=
  {y : Fin (n - 1) → ZMod p | (ZMod.headTailLinearEquiv p hn).symm (k, y) ∈ A}

private lemma image_headTail_symm_coordSlice {p n : ℕ} (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    (fun y ↦ (ZMod.headTailLinearEquiv p hn).symm (k, y)) '' coordSlice hn A k =
      {x ∈ A | x ⟨0, hn⟩ = k} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, coordSlice]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, ZMod.headTailLinearEquiv_symm_apply_zero p hn (k, y)⟩
  · rintro ⟨hxA, hx0⟩
    have hex : ZMod.headTailLinearEquiv p hn x =
        (k, (ZMod.headTailLinearEquiv p hn x).2) := Prod.ext hx0 rfl
    have hsymm : (ZMod.headTailLinearEquiv p hn).symm
        (k, (ZMod.headTailLinearEquiv p hn x).2) = x := by
      rw [← hex, (ZMod.headTailLinearEquiv p hn).symm_apply_apply]
    exact ⟨(ZMod.headTailLinearEquiv p hn x).2, hsymm.symm ▸ hxA, hsymm⟩

private lemma inj_headTail_symm_mk {p n : ℕ} (hn : 1 ≤ n) (k : ZMod p) :
    Function.Injective (fun y : Fin (n - 1) → ZMod p ↦
      (ZMod.headTailLinearEquiv p hn).symm (k, y)) :=
  fun _ _ h ↦ (Prod.mk.inj ((ZMod.headTailLinearEquiv p hn).symm.injective h)).2

private lemma ncard_coordSlice_eq {p n : ℕ} (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    (coordSlice hn A k).ncard = {x ∈ A | x ⟨0, hn⟩ = k}.ncard := by
  rw [← image_headTail_symm_coordSlice hn A k,
    Set.ncard_image_of_injective _ (inj_headTail_symm_mk hn k)]

private lemma coordSlice_eq_empty_iff {p n : ℕ} (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    coordSlice hn A k = ∅ ↔ {x ∈ A | x ⟨0, hn⟩ = k} = ∅ := by
  rw [← image_headTail_symm_coordSlice hn A k, Set.image_eq_empty]

private lemma coordSlice_eq_of_iUnion {p n : ℕ} (hn : 1 ≤ n)
    {A_fiber : ZMod p → Set (Fin (n - 1) → ZMod p)}
    {A : Set (Fin n → ZMod p)}
    (hA_eq : A = ⋃ k : ZMod p, (ZMod.headTailLinearEquiv p hn).symm '' ({k} ×ˢ A_fiber k))
    (k : ZMod p) :
    coordSlice hn A k = A_fiber k := by
  ext y
  change (ZMod.headTailLinearEquiv p hn).symm (k, y) ∈ A ↔ y ∈ A_fiber k
  rw [hA_eq]
  simp only [Set.mem_iUnion, Set.mem_image,
    (ZMod.headTailLinearEquiv p hn).symm.injective.eq_iff, Set.mem_prod, Set.mem_singleton_iff,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨k', k'', y', ⟨rfl, hy'⟩, rfl, rfl⟩
    exact hy'
  · intro hy
    exact ⟨k, k, y, ⟨rfl, hy⟩, rfl, rfl⟩

private lemma disjoint_add_coordSlice_of_isSumFree {p n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hsf : A.IsSumFree) (i j : ZMod p) :
    Disjoint (coordSlice hn A i + coordSlice hn A j) (coordSlice hn A (i + j)) := by
  rw [Set.disjoint_left]
  rintro _ hz1 hz2
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.mp hz1
  have hsum :
      (ZMod.headTailLinearEquiv p hn).symm (i, y₁) +
        (ZMod.headTailLinearEquiv p hn).symm (j, y₂) =
      (ZMod.headTailLinearEquiv p hn).symm (i + j, y₁ + y₂) := by
    rw [← map_add]
    rfl
  exact hsf hy₁ hy₂ (hsum ▸ hz2)

private lemma sum_ncard_coordSlice_eleven {n : ℕ} (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod 11)) :
    ∑ k : ZMod 11, (coordSlice hn A k).ncard = A.ncard := by
  classical
  have hterm (k : ZMod 11) :
      (coordSlice hn A k).ncard = #(A.toFinset.filter fun x ↦ x ⟨0, hn⟩ = k) := by
    rw [ncard_coordSlice_eq hn A k, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simp_rw [hterm]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _), Set.ncard_eq_toFinset_card']

/-! ### 2. Core fiber-family combinatorial estimates modulo 11 -/

private lemma natCard_fin_eleven_pow (ℓ : ℕ) :
    Nat.card (Fin ℓ → ZMod 11) = 11 ^ ℓ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma ncard_neg_set {G : Type*} [InvolutiveNeg G] (S : Set G) :
    (-S).ncard = S.ncard := by
  have heq : -S = Neg.neg '' S := by ext x; simp
  rw [heq, Set.ncard_image_of_injective S neg_injective]

private lemma disjoint_sub_of_disjoint_add {ℓ : ℕ}
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    (i j : ZMod 11) :
    Disjoint (F i - F j) (F (i - j)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.mp hz1
  have hmem : y + (x - y) ∈ F j + F (i - j) := Set.add_mem_add hy hz2
  rw [add_sub_cancel] at hmem
  exact Set.disjoint_left.mp (hsf j (i - j)) hmem (by rwa [add_sub_cancel])

private lemma eleven_pow_eq_mul_pred {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    11 ^ ℓ = 11 * 11 ^ (ℓ - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']

private lemma three_distinct_mod_eleven {i j : ZMod 11}
    (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    i + j ≠ i - j ∧ i + j ≠ j - i ∧ i - j ≠ j - i := by
  have h62 : (6 : ZMod 11) * 2 = 1 := by decide
  have hcancel : ∀ x : ZMod 11, (2 : ZMod 11) * x = 0 → x = 0 := fun x hx ↦ by
    calc x = ((6 : ZMod 11) * 2) * x := by rw [h62, one_mul]
      _ = 6 * (2 * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  refine ⟨fun h ↦ hj (hcancel j ?_), fun h ↦ hi (hcancel i ?_),
    fun h ↦ hij (sub_eq_zero.mp (hcancel (i - j) ?_))⟩
  · calc (2 : ZMod 11) * j = (i + j) - (i - j) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · calc (2 : ZMod 11) * i = (i + j) - (j - i) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · calc (2 : ZMod 11) * (i - j) = (i - j) - (j - i) := by ring
      _ = 0 := sub_eq_zero.mpr h

private lemma ncard_pair_le_eleven_pow_aux {ℓ : ℕ}
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    (F i).ncard + (F j).ncard ≤ 11 ^ ℓ := by
  by_contra hgt_not
  have hgt : Nat.card (Fin ℓ → ZMod 11) < (F i).ncard + (F j).ncard := by
    rw [natCard_fin_eleven_pow]
    omega
  have hcov_add : F i + F j = Set.univ := Set.add_eq_univ_of_ncard_add_ncard_gt hgt
  have hcov_sub1 : F i - F j = Set.univ := by
    rw [sub_eq_add_neg]
    exact Set.add_eq_univ_of_ncard_add_ncard_gt (by rwa [ncard_neg_set])
  have hcov_sub2 : F j - F i = Set.univ := by
    rw [sub_eq_add_neg]
    exact Set.add_eq_univ_of_ncard_add_ncard_gt (by rw [ncard_neg_set, add_comm]; exact hgt)
  have hempty_add : F (i + j) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      Set.disjoint_left.mp (hsf i j) (hcov_add ▸ Set.mem_univ z) hz
  have hempty_sub1 : F (i - j) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      Set.disjoint_left.mp (disjoint_sub_of_disjoint_add hsf i j) (hcov_sub1 ▸ Set.mem_univ z) hz
  have hempty_sub2 : F (j - i) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      Set.disjoint_left.mp (disjoint_sub_of_disjoint_add hsf j i) (hcov_sub2 ▸ Set.mem_univ z) hz
  obtain ⟨h12, h13, h23⟩ := three_distinct_mod_eleven hij hi hj
  let T : Set (ZMod 11) := {i + j, i - j, j - i}
  have hT_sub : T ⊆ {k : ZMod 11 | F k = ∅} := by
    rintro k (rfl | rfl | rfl)
    · exact hempty_add
    · exact hempty_sub1
    · exact hempty_sub2
  have hT_card : T.ncard = 3 := by
    dsimp only [T]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle : T.ncard ≤ {k : ZMod 11 | F k = ∅}.ncard := Set.ncard_le_ncard hT_sub
  omega

private lemma ncard_triple_le_twelve_mul_pow_aux {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hij0 : i + j ≠ 0) :
    (F i).ncard + (F j).ncard + (F (i + j)).ncard ≤ 12 * 11 ^ (ℓ - 1) := by
  have hpow : 11 ^ ℓ ≤ 12 * 11 ^ (ℓ - 1) := by
    rw [eleven_pow_eq_mul_pred hℓ]
    omega
  have hij_ne_i : i + j ≠ i := fun h ↦ hj (add_eq_left.mp h)
  have hij_ne_j : i + j ≠ j := fun h ↦ hi (add_eq_right.mp h)
  by_cases hFi : (F i).Nonempty
  · by_cases hFj : (F j).Nonempty
    · by_cases hFij : (F (i + j)).Nonempty
      · exact Set.ncard_add_ncard_add_ncard_le_of_disjoint_add (by decide : Nat.Prime 11)
          hℓ hFi hFj hFij (hsf i j)
      · rw [Set.not_nonempty_iff_eq_empty.mp hFij, Set.ncard_empty, add_zero]
        exact (ncard_pair_le_eleven_pow_aux hempty hsf hij hi hj).trans hpow
    · rw [Set.not_nonempty_iff_eq_empty.mp hFj, Set.ncard_empty, add_zero]
      exact (ncard_pair_le_eleven_pow_aux hempty hsf hij_ne_i.symm hi hij0).trans hpow
  · rw [Set.not_nonempty_iff_eq_empty.mp hFi, Set.ncard_empty, zero_add]
    exact (ncard_pair_le_eleven_pow_aux hempty hsf hij_ne_j.symm hj hij0).trans hpow

private lemma empty_zero_and_sum_le_six_of_abcd {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hij0 : i + j ≠ 0)
    (hgt : (122 / 11 : ℝ) * (11 : ℝ) ^ (ℓ - 1) <
      (((F i).ncard + (F j).ncard + (F (i + j)).ncard : ℕ) : ℝ))
    (hdiff : (F i - F (i + j)).ncard < (F j).ncard + 11 ^ (ℓ - 1)) :
    F 0 = ∅ ∧ (F i).ncard + (F (i + j)).ncard ≤ 6 * 11 ^ (ℓ - 1) := by
  have hij_ne_i : i + j ≠ i := fun h ↦ hj (add_eq_left.mp h)
  have hij_ne_j : i + j ≠ j := fun h ↦ hi (add_eq_right.mp h)
  have hpow_eq : (11 ^ ℓ : ℝ) = 11 * (11 : ℝ) ^ (ℓ - 1) := by
    exact_mod_cast eleven_pow_eq_mul_pred hℓ
  have hpow_pos : (0 : ℝ) < (11 : ℝ) ^ (ℓ - 1) := by positivity
  have hgt_eleven : 11 ^ ℓ < (F i).ncard + (F j).ncard + (F (i + j)).ncard := by
    by_contra hle_not
    have hle_real : (((F i).ncard + (F j).ncard + (F (i + j)).ncard : ℕ) : ℝ) ≤
        11 * (11 : ℝ) ^ (ℓ - 1) := by
      have hcast : (((F i).ncard + (F j).ncard + (F (i + j)).ncard : ℕ) : ℝ) ≤ (11 ^ ℓ : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt hle_not
      linarith [hcast, hpow_eq]
    nlinarith [hgt, hle_real, hpow_pos]
  have hFi : (F i).Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, Set.ncard_empty, zero_add] at hgt_eleven
    have hpair := ncard_pair_le_eleven_pow_aux hempty hsf hij_ne_j.symm hj hij0
    omega
  have hFj : (F j).Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, Set.ncard_empty, add_zero] at hgt_eleven
    have hpair := ncard_pair_le_eleven_pow_aux hempty hsf hij_ne_i.symm hi hij0
    omega
  have hFij : (F (i + j)).Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, Set.ncard_empty, add_zero] at hgt_eleven
    have hpair := ncard_pair_le_eleven_pow_aux hempty hsf hij hi hj
    omega
  have hb_nat : (11 ^ 2 + 1) * 11 ^ (ℓ - 1) <
      11 * ((F i).ncard + (F j).ncard + (F (i + j)).ncard) := by
    have hb_real : (((11 ^ 2 + 1) * 11 ^ (ℓ - 1) : ℕ) : ℝ) <
        ((11 * ((F i).ncard + (F j).ncard + (F (i + j)).ncard) : ℕ) : ℝ) := by
      push_cast at hgt ⊢
      linarith [hgt]
    exact_mod_cast hb_real
  obtain ⟨hBB_univ, hAC_le⟩ :=
    Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul
      (by decide : Nat.Prime 11) (by decide : Odd 11) hℓ hFi hFj hFij (hsf i j) hb_nat hdiff
  have hF0 : F 0 = ∅ := by
    have hdisj := disjoint_sub_of_disjoint_add hsf j j
    rw [sub_self, hBB_univ] at hdisj
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      Set.disjoint_left.mp hdisj (Set.mem_univ z) hz
  exact ⟨hF0, hAC_le⟩

private lemma empty_zero_and_scaled_le_six_of_abcd {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hij0 : i + j ≠ 0)
    (hgt : 122 / 11 <
      ((F i).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1) +
        ((F j).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1) +
        ((F (i + j)).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1))
    (hdiff : (F i - F (i + j)).ncard < (F j).ncard + 11 ^ (ℓ - 1)) :
    F 0 = ∅ ∧
      ((F i).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1) +
        ((F (i + j)).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1) ≤ 6 := by
  have hc_pos : (0 : ℝ) < (11 : ℝ) ^ (ℓ - 1) := by positivity
  have hmul_gt : (122 / 11 : ℝ) * (11 : ℝ) ^ (ℓ - 1) <
      (((F i).ncard + (F j).ncard + (F (i + j)).ncard : ℕ) : ℝ) := by
    rw [← add_div, ← add_div, lt_div_iff₀ hc_pos] at hgt
    push_cast
    exact hgt
  obtain ⟨hF0, hAC_nat⟩ :=
    empty_zero_and_sum_le_six_of_abcd hℓ hempty hsf hij hi hj hij0 hmul_gt hdiff
  refine ⟨hF0, ?_⟩
  rw [← add_div, div_le_iff₀ hc_pos]
  have hcast : (((F i).ncard + (F (i + j)).ncard : ℕ) : ℝ) ≤ ((6 * 11 ^ (ℓ - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hAC_nat
  simpa using hcast

private lemma paired_bounds_of_fiber_family {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j))) :
    let c : ℝ := (11 : ℝ) ^ (ℓ - 1)
    let αf : ZMod 11 → ℝ := fun k ↦ ((F k).ncard : ℝ) / c
    let β : ℕ → ℝ := fun k ↦ αf (k : ZMod 11) + αf (-(k : ZMod 11))
    (∀ {i j : ZMod 11}, i ≠ j → i ≠ 0 → j ≠ 0 → i + j ≠ 0 →
      αf i + αf j + αf (i + j) ≤ 12) ∧
      β 1 + 2 * β 5 ≤ 24 ∧
      β 2 + β 4 + β 5 ≤ 24 ∧
      β 3 + 2 * β 4 ≤ 24 ∧
      2 * β 3 + β 5 ≤ 24 ∧
      β 5 ≤ 11 := by
  set c : ℝ := (11 : ℝ) ^ (ℓ - 1)
  have hc_pos : 0 < c := by positivity
  let αf : ZMod 11 → ℝ := fun k ↦ ((F k).ncard : ℝ) / c
  let β : ℕ → ℝ := fun k ↦ αf (k : ZMod 11) + αf (-(k : ZMod 11))
  have htriple_α : ∀ {i j : ZMod 11}, i ≠ j → i ≠ 0 → j ≠ 0 → i + j ≠ 0 →
      αf i + αf j + αf (i + j) ≤ 12 := by
    intro i j hij hi hj hij0
    dsimp only [αf]
    rw [← add_div, ← add_div, div_le_iff₀ hc_pos]
    have hnat := ncard_triple_le_twelve_mul_pow_aux hℓ hempty hsf hij hi hj hij0
    have hcast :
        (((F i).ncard + (F j).ncard + (F (i + j)).ncard : ℕ) : ℝ) ≤
          ((12 * 11 ^ (ℓ - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [c] using hcast
  have h5_le : β 5 ≤ 11 := by
    dsimp only [β, αf]
    rw [show (-(5 : ℕ) : ZMod 11) = 6 by decide]
    norm_num only [Nat.cast_ofNat]
    rw [← add_div, div_le_iff₀ hc_pos]
    have hnat := ncard_pair_le_eleven_pow_aux hempty hsf
      (i := 5) (j := 6) (by decide) (by decide) (by decide)
    rw [eleven_pow_eq_mul_pred hℓ] at hnat
    have hcast : (((F 5).ncard + (F 6).ncard : ℕ) : ℝ) ≤ ((11 * 11 ^ (ℓ - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [c] using hcast
  have hβ1_eq : β 1 = αf 1 + αf 10 := by
    dsimp only [β]; rw [show (-(1 : ℕ) : ZMod 11) = 10 by decide]; norm_num
  have hβ2_eq : β 2 = αf 2 + αf 9 := by
    dsimp only [β]; rw [show (-(2 : ℕ) : ZMod 11) = 9 by decide]; norm_num
  have hβ3_eq : β 3 = αf 3 + αf 8 := by
    dsimp only [β]; rw [show (-(3 : ℕ) : ZMod 11) = 8 by decide]; norm_num
  have hβ4_eq : β 4 = αf 4 + αf 7 := by
    dsimp only [β]; rw [show (-(4 : ℕ) : ZMod 11) = 7 by decide]; norm_num
  have hβ5_eq : β 5 = αf 5 + αf 6 := by
    dsimp only [β]; rw [show (-(5 : ℕ) : ZMod 11) = 6 by decide]; norm_num
  have h15 : β 1 + 2 * β 5 ≤ 24 := by
    have ha := htriple_α (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide)
    have hb := htriple_α (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide)
    rw [show (1 : ZMod 11) + 5 = 6 by decide] at ha
    rw [show (10 : ZMod 11) + 6 = 5 by decide] at hb
    linarith
  have h245 : β 2 + β 4 + β 5 ≤ 24 := by
    have ha := htriple_α (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide)
    have hb := htriple_α (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide)
    rw [show (2 : ZMod 11) + 4 = 6 by decide] at ha
    rw [show (9 : ZMod 11) + 7 = 5 by decide] at hb
    linarith
  have h34 : β 3 + 2 * β 4 ≤ 24 := by
    have ha := htriple_α (i := 3) (j := 4) (by decide) (by decide) (by decide) (by decide)
    have hb := htriple_α (i := 8) (j := 7) (by decide) (by decide) (by decide) (by decide)
    rw [show (3 : ZMod 11) + 4 = 7 by decide] at ha
    rw [show (8 : ZMod 11) + 7 = 4 by decide] at hb
    linarith
  have h35 : 2 * β 3 + β 5 ≤ 24 := by
    have ha := htriple_α (i := 3) (j := 5) (by decide) (by decide) (by decide) (by decide)
    have hb := htriple_α (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide)
    rw [show (3 : ZMod 11) + 5 = 8 by decide] at ha
    rw [show (8 : ZMod 11) + 6 = 3 by decide] at hb
    linarith
  exact ⟨htriple_α, h15, h245, h34, h35, h5_le⟩

private lemma diff_lt_of_ten_lt_pair_five {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    (hβ5_gt : 10 <
      ((F 5).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1) + ((F 6).ncard : ℝ) / (11 : ℝ) ^ (ℓ - 1)) :
    (F 4 - F (4 + 5)).ncard < (F 5).ncard + 11 ^ (ℓ - 1) ∧
      (F 7 - F (7 + 6)).ncard < (F 6).ncard + 11 ^ (ℓ - 1) := by
  have hc_pos : (0 : ℝ) < (11 : ℝ) ^ (ℓ - 1) := by positivity
  have hpow_nat : 11 ^ ℓ = 11 * 11 ^ (ℓ - 1) := eleven_pow_eq_mul_pred hℓ
  have h56_nat : 10 * 11 ^ (ℓ - 1) < (F 5).ncard + (F 6).ncard := by
    rw [← add_div, lt_div_iff₀ hc_pos] at hβ5_gt
    have hreal : ((10 * 11 ^ (ℓ - 1) : ℕ) : ℝ) < (((F 5).ncard + (F 6).ncard : ℕ) : ℝ) := by
      push_cast
      exact hβ5_gt
    exact_mod_cast hreal
  refine ⟨?_, ?_⟩
  · rw [show (4 : ZMod 11) + 5 = 9 by decide]
    have hdisj : Disjoint (F 4 - F 9) (F 6) := by
      have h := disjoint_sub_of_disjoint_add hsf 4 9
      rwa [show (4 : ZMod 11) - 9 = 6 by decide] at h
    have hunion : (F 4 - F 9).ncard + (F 6).ncard ≤ 11 * 11 ^ (ℓ - 1) := by
      rw [← Set.ncard_union_eq hdisj, ← hpow_nat, ← natCard_fin_eleven_pow]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ _)
    omega
  · rw [show (7 : ZMod 11) + 6 = 2 by decide]
    have hdisj : Disjoint (F 7 - F 2) (F 5) := by
      have h := disjoint_sub_of_disjoint_add hsf 7 2
      rwa [show (7 : ZMod 11) - 2 = 5 by decide] at h
    have hunion : (F 7 - F 2).ncard + (F 5).ncard ≤ 11 * 11 ^ (ℓ - 1) := by
      rw [← Set.ncard_union_eq hdisj, ← hpow_nat, ← natCard_fin_eleven_pow]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ _)
    omega

private lemma sum_Icc_one_sub_cos_lt_eleven_div_eight_aux {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : ZMod 11 → Set (Fin ℓ → ZMod 11)}
    (hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2)
    (hsf : ∀ i j : ZMod 11, Disjoint (F i + F j) (F (i + j)))
    (hcard : 3 * 11 ^ ℓ ≤ ∑ k : ZMod 11, (F k).ncard) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
      (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * ((F (k : ZMod 11)).ncard : ℝ) <
      11 * ((∑ k : ZMod 11, (F k).ncard : ℕ) : ℝ) / 8 := by
  by_contra hnot_lt
  have hge := le_of_not_gt hnot_lt
  set c : ℝ := (11 : ℝ) ^ (ℓ - 1)
  have hc_pos : 0 < c := by positivity
  let αf : ZMod 11 → ℝ := fun k ↦ ((F k).ncard : ℝ) / c
  let α : ℝ := ((∑ k : ZMod 11, (F k).ncard : ℕ) : ℝ) / c
  let β : ℕ → ℝ := fun k ↦ αf (k : ZMod 11) + αf (-(k : ZMod 11))
  have hαf_nn : ∀ k : ZMod 11, 0 ≤ αf k := fun k ↦ div_nonneg (Nat.cast_nonneg _) hc_pos.le
  have hβ_nn : ∀ k ∈ Finset.Icc (1 : ℕ) 5, 0 ≤ β k := fun _ _ ↦ add_nonneg (hαf_nn _) (hαf_nn _)
  have hα_ge : 33 ≤ α := by
    dsimp only [α]
    rw [le_div_iff₀ hc_pos]
    have hcard_mul : 33 * 11 ^ (ℓ - 1) ≤ ∑ k : ZMod 11, (F k).ncard := by
      have hcard' := eleven_pow_eq_mul_pred hℓ ▸ hcard; omega
    simpa [c] using (Nat.cast_le.mpr hcard_mul :
      ((33 * 11 ^ (ℓ - 1) : ℕ) : ℝ) ≤ ((∑ k : ZMod 11, (F k).ncard : ℕ) : ℝ))
  have hα_decomp : α = αf 0 + (β 1 + β 2 + β 3 + β 4 + β 5) := by
    have hsum_eq : α = ∑ x : ZMod 11, αf x := by
      dsimp only [α, αf]
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      simp_rw [div_eq_mul_inv]
    rw [hsum_eq, ZMod.sum_univ_eleven_eq_zero_add_paired]; dsimp only [β]; norm_num
  obtain ⟨htriple_α, h15, h245, h34, h35, h5_le⟩ := paired_bounds_of_fiber_family hℓ hempty hsf
  have hβ2_eq : β 2 = αf 2 + αf 9 := by
    dsimp only [β]; rw [show (-(2 : ℕ) : ZMod 11) = 9 by decide]; norm_num
  have hβ4_eq : β 4 = αf 4 + αf 7 := by
    dsimp only [β]; rw [show (-(4 : ℕ) : ZMod 11) = 7 by decide]; norm_num
  have hβ5_eq : β 5 = αf 5 + αf 6 := by
    dsimp only [β]; rw [show (-(5 : ℕ) : ZMod 11) = 6 by decide]; norm_num
  have hcos_paired : 11 * α / 8 ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 5, (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * β k := by
    have hdiv := div_le_div_of_nonneg_right hge hc_pos.le
    have hlhs : 11 * ((∑ k : ZMod 11, (F k).ncard : ℕ) : ℝ) / 8 / c = 11 * α / 8 := by
      dsimp only [α]; ring
    have hrhs :
        (∑ k ∈ Finset.Icc (1 : ℕ) 10,
          (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * ((F (k : ZMod 11)).ncard : ℝ)) / c =
        ∑ k ∈ Finset.Icc (1 : ℕ) 10,
          (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * αf (k : ZMod 11) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [αf]; ring
    rwa [hlhs, hrhs, ZMod.sum_Icc_one_sub_cos_two_mul_pi_div_eleven_neg] at hdiv
  have hcos_rat := Real.eleven_div_eight_mul_le_of_le_sum_one_sub_cos_eleven hβ_nn hcos_paired
  obtain ⟨hβ5_gt, h245_gt⟩ := Real.ten_lt_and_lt_sum_of_eleven_lp hα_ge
    (by linarith [hα_decomp, hαf_nn 0]) h15 h245 h34 h35 h5_le hcos_rat
  obtain ⟨hdiff49, hdiff72⟩ := diff_lt_of_ten_lt_pair_five hℓ hsf (hβ5_eq ▸ hβ5_gt)
  have hF0 : F 0 = ∅ := by
    have hsplit : 122 / 11 < αf 4 + αf 5 + αf (4 + 5) ∨
        122 / 11 < αf 7 + αf 6 + αf (7 + 6) := by
      rw [show (4 : ZMod 11) + 5 = 9 by decide, show (7 : ZMod 11) + 6 = 2 by decide]
      by_contra hnot; push Not at hnot; linarith [hnot.1, hnot.2, h245_gt, hβ2_eq, hβ4_eq, hβ5_eq]
    rcases hsplit with h1 | h2
    · exact (empty_zero_and_scaled_le_six_of_abcd hℓ hempty hsf
        (by decide) (by decide) (by decide) (by decide) h1 hdiff49).1
    · exact (empty_zero_and_scaled_le_six_of_abcd hℓ hempty hsf
        (by decide) (by decide) (by decide) (by decide) h2 hdiff72).1
  have hαf0 : αf 0 = 0 := by dsimp only [αf]; rw [hF0, Set.ncard_empty, Nat.cast_zero, zero_div]
  have h231_gt : 231 / 10 < β 2 + β 4 + β 5 :=
    Real.two_hundred_thirty_one_div_ten_lt_of_sum_eq_eleven_lp
      hα_ge (by linarith [hα_decomp, hαf0]) h15 h34 h35 hcos_rat
  have h459_le : αf 4 + αf 5 + αf 9 ≤ 12 := by
    simpa [show (4 : ZMod 11) + 5 = 9 by decide] using
      htriple_α (i := 4) (j := 5) (by decide) (by decide) (by decide) (by decide)
  have h762_le : αf 7 + αf 6 + αf 2 ≤ 12 := by
    simpa [show (7 : ZMod 11) + 6 = 2 by decide] using
      htriple_α (i := 7) (j := 6) (by decide) (by decide) (by decide) (by decide)
  have h49_α : αf 4 + αf 9 ≤ 6 := by
    have hgt : 122 / 11 < αf 4 + αf 5 + αf (4 + 5) := by
      rw [show (4 : ZMod 11) + 5 = 9 by decide]; linarith [h231_gt, h762_le]
    simpa [show (4 : ZMod 11) + 5 = 9 by decide] using
      (empty_zero_and_scaled_le_six_of_abcd hℓ hempty hsf
        (by decide) (by decide) (by decide) (by decide) hgt hdiff49).2
  have h72_α : αf 7 + αf 2 ≤ 6 := by
    have hgt : 122 / 11 < αf 7 + αf 6 + αf (7 + 6) := by
      rw [show (7 : ZMod 11) + 6 = 2 by decide]; linarith [h231_gt, h459_le]
    simpa [show (7 : ZMod 11) + 6 = 2 by decide] using
      (empty_zero_and_scaled_le_six_of_abcd hℓ hempty hsf
        (by decide) (by decide) (by decide) (by decide) hgt hdiff72).2
  change β 5 ≤ 11 at h5_le
  linarith [h231_gt, h49_α, h72_α, h5_le, hβ2_eq, hβ4_eq]

/-! ### 3. Public pairwise and triple fiber bounds -/

/-- If $1 \le n$, $A = \bigsqcup_{k \in \mathbb{Z}/11\mathbb{Z}} \{k\} \times A_k \subseteq
(\mathbb{Z}/11\mathbb{Z})^n$ is sum-free, and at most two of the fibers $A_k$ are empty, then
$|A_i| + |A_j| \le 11^{n-1}$ for all distinct nonzero $i, j \in \mathbb{Z}/11\mathbb{Z}$. -/
theorem ncard_fiber_add_ncard_fiber_le_of_empty_le_two
    {n : ℕ} (hn : 1 ≤ n)
    {A_fiber : ZMod 11 → Set (Fin (n - 1) → ZMod 11)}
    {A : Set (Fin n → ZMod 11)}
    (hA_eq : A = ⋃ k : ZMod 11,
      (ZMod.headTailLinearEquiv 11 hn).symm '' ({k} ×ˢ A_fiber k))
    (hempty : {k : ZMod 11 | A_fiber k = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    (A_fiber i).ncard + (A_fiber j).ncard ≤ 11 ^ (n - 1) := by
  have heq : coordSlice hn A = A_fiber := funext (coordSlice_eq_of_iUnion hn hA_eq)
  have hsf_fib : ∀ u v : ZMod 11, Disjoint (A_fiber u + A_fiber v) (A_fiber (u + v)) :=
    heq ▸ disjoint_add_coordSlice_of_isSumFree hn hsf
  exact ncard_pair_le_eleven_pow_aux hempty hsf_fib hij hi hj

/-- If $2 \le n$, $A = \bigsqcup_{k \in \mathbb{Z}/11\mathbb{Z}} \{k\} \times A_k \subseteq
(\mathbb{Z}/11\mathbb{Z})^n$ is sum-free, and at most two of the fibers $A_k$ are empty, then
$|A_i| + |A_j| + |A_{i+j}| \le 12 \cdot 11^{n-2}$ for all distinct nonzero
$i, j \in \mathbb{Z}/11\mathbb{Z}$ with $i + j \ne 0$. -/
theorem ncard_fiber_add_three_le_of_empty_le_two
    {n : ℕ} (hn : 2 ≤ n)
    {A_fiber : ZMod 11 → Set (Fin (n - 1) → ZMod 11)}
    {A : Set (Fin n → ZMod 11)}
    (hA_eq : A = ⋃ k : ZMod 11,
      (ZMod.headTailLinearEquiv 11 (Nat.one_le_of_lt hn)).symm '' ({k} ×ˢ A_fiber k))
    (hempty : {k : ZMod 11 | A_fiber k = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hij0 : i + j ≠ 0) :
    (A_fiber i).ncard + (A_fiber j).ncard + (A_fiber (i + j)).ncard ≤ 12 * 11 ^ (n - 2) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have heq : coordSlice hn1 A = A_fiber := funext (coordSlice_eq_of_iUnion hn1 hA_eq)
  have hsf_fib : ∀ u v : ZMod 11, Disjoint (A_fiber u + A_fiber v) (A_fiber (u + v)) :=
    heq ▸ disjoint_add_coordSlice_of_isSumFree hn1 hsf
  have h := ncard_triple_le_twelve_mul_pow_aux (by omega : 1 ≤ n - 1) hempty hsf_fib hij hi hj hij0
  simpa only [Nat.sub_sub] using h

/-- Direct coordinate-slice form of `ZMod.ncard_fiber_add_ncard_fiber_le_of_empty_le_two`: if
$1 \le n$, $A \subseteq \mathrm{Fin}\,n \to \mathrm{ZMod}\,11$ is sum-free, and at most two
first-coordinate slices `{x ∈ A | x ⟨0, hn⟩ = k}` are empty, then
`|{x ∈ A | x ⟨0, hn⟩ = i}| + |{x ∈ A | x ⟨0, hn⟩ = j}| ≤ 11 ^ (n - 1)` for all distinct nonzero
`i, j : ZMod 11`. -/
theorem ncard_slice_add_ncard_slice_le_of_empty_le_two
    {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod 11)}
    (hempty : {k : ZMod 11 | {x ∈ A | x ⟨0, hn⟩ = k} = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    {x ∈ A | x ⟨0, hn⟩ = i}.ncard + {x ∈ A | x ⟨0, hn⟩ = j}.ncard ≤ 11 ^ (n - 1) := by
  have hempty' : {k : ZMod 11 | coordSlice hn A k = ∅}.ncard ≤ 2 := by
    have hset : {k : ZMod 11 | coordSlice hn A k = ∅} =
        {k : ZMod 11 | {x ∈ A | x ⟨0, hn⟩ = k} = ∅} := by
      ext k
      exact coordSlice_eq_empty_iff hn A k
    rwa [hset]
  rw [← ncard_coordSlice_eq hn A i, ← ncard_coordSlice_eq hn A j]
  exact ncard_pair_le_eleven_pow_aux hempty' (disjoint_add_coordSlice_of_isSumFree hn hsf)
    hij hi hj

/-- Direct coordinate-slice form of `ZMod.ncard_fiber_add_three_le_of_empty_le_two`: if $2 \le n$,
$A \subseteq \mathrm{Fin}\,n \to \mathrm{ZMod}\,11$ is sum-free, and at most two first-coordinate
slices are empty, then
`|{x ∈ A | x 0 = i}| + |{x ∈ A | x 0 = j}| + |{x ∈ A | x 0 = i + j}| ≤ 12 * 11 ^ (n - 2)` for all
distinct nonzero `i, j : ZMod 11` with `i + j ≠ 0`. -/
theorem ncard_slice_add_three_le_of_empty_le_two
    {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 11)}
    (hempty : {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k} = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    {i j : ZMod 11} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (hij0 : i + j ≠ 0) :
    {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = i}.ncard +
      {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = j}.ncard +
      {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = i + j}.ncard ≤ 12 * 11 ^ (n - 2) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have hempty' : {k : ZMod 11 | coordSlice hn1 A k = ∅}.ncard ≤ 2 := by
    have hset : {k : ZMod 11 | coordSlice hn1 A k = ∅} =
        {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k} = ∅} := by
      ext k
      exact coordSlice_eq_empty_iff hn1 A k
    rwa [hset]
  rw [← ncard_coordSlice_eq hn1 A i, ← ncard_coordSlice_eq hn1 A j,
    ← ncard_coordSlice_eq hn1 A (i + j)]
  have h := ncard_triple_le_twelve_mul_pow_aux (by omega : 1 ≤ n - 1) hempty'
    (disjoint_add_coordSlice_of_isSumFree hn1 hsf) hij hi hj hij0
  simpa only [Nat.sub_sub] using h

/-! ### 4. Strict cosine slice inequality modulo 11 -/

/-- **Strict cosine slice bound modulo 11 (explicit fiber-family form)**: if $2 \le n$, at most two
of the sets `A_fiber k ⊆ Fin (n - 1) → ZMod 11` (`k : ZMod 11`) are empty, and
`A = ⋃ k : ZMod 11, (ZMod.headTailLinearEquiv 11 _).symm '' ({k} ×ˢ A_fiber k)` is a sum-free
subset of `Fin n → ZMod 11` with `3 * 11 ^ (n - 1) ≤ A.ncard`, then
`∑ k ∈ Finset.Icc 1 10, (1 - cos (2 * k * π / 11)) * |A_fiber k| < 11 * |A| / 8`. -/
theorem sum_Icc_one_sub_cos_mul_ncard_fiber_lt_eleven_div_eight
    {n : ℕ} (hn : 2 ≤ n)
    {A_fiber : ZMod 11 → Set (Fin (n - 1) → ZMod 11)}
    {A : Set (Fin n → ZMod 11)}
    (hA_eq : A = ⋃ k : ZMod 11,
      (ZMod.headTailLinearEquiv 11 (Nat.one_le_of_lt hn)).symm '' ({k} ×ˢ A_fiber k))
    (hempty : {k : ZMod 11 | A_fiber k = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    (hcard : 3 * 11 ^ (n - 1) ≤ A.ncard) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
      (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * ((A_fiber (k : ZMod 11)).ncard : ℝ) <
      11 * (A.ncard : ℝ) / 8 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have heq : coordSlice hn1 A = A_fiber := funext (coordSlice_eq_of_iUnion hn1 hA_eq)
  have hsf_fib : ∀ u v : ZMod 11, Disjoint (A_fiber u + A_fiber v) (A_fiber (u + v)) :=
    heq ▸ disjoint_add_coordSlice_of_isSumFree hn1 hsf
  have hsum : ∑ k : ZMod 11, (A_fiber k).ncard = A.ncard := by
    rw [← heq, sum_ncard_coordSlice_eleven hn1 A]
  rw [← hsum] at hcard ⊢
  exact sum_Icc_one_sub_cos_lt_eleven_div_eight_aux (by omega : 1 ≤ n - 1) hempty hsf_fib hcard

/-- **Strict cosine slice bound modulo 11 (direct subset form)**: if $2 \le n$ and
`A : Set (Fin n → ZMod 11)` is a sum-free subset of size `3 * 11 ^ (n - 1) ≤ A.ncard` such that at
most two first-coordinate slices `{x ∈ A | x ⟨0, _⟩ = k}` are empty, then
`∑ k ∈ Finset.Icc 1 10, (1 - cos (2 * k * π / 11)) * |{x ∈ A | x 0 = k}| < 11 * |A| / 8`. -/
theorem sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight
    {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 11)}
    (hempty : {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k} = ∅}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    (hcard : 3 * 11 ^ (n - 1) ≤ A.ncard) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
      (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
        ({x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = (k : ZMod 11)}.ncard : ℝ) <
      11 * (A.ncard : ℝ) / 8 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have hempty' : {k : ZMod 11 | coordSlice hn1 A k = ∅}.ncard ≤ 2 := by
    have hset : {k : ZMod 11 | coordSlice hn1 A k = ∅} =
        {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k} = ∅} := by
      ext k
      exact coordSlice_eq_empty_iff hn1 A k
    rwa [hset]
  have hsum : ∑ k : ZMod 11, (coordSlice hn1 A k).ncard = A.ncard :=
    sum_ncard_coordSlice_eleven hn1 A
  have hcard' : 3 * 11 ^ (n - 1) ≤ ∑ k : ZMod 11, (coordSlice hn1 A k).ncard := hsum.symm ▸ hcard
  have hlt := sum_Icc_one_sub_cos_lt_eleven_div_eight_aux (by omega : 1 ≤ n - 1) hempty'
    (disjoint_add_coordSlice_of_isSumFree hn1 hsf) hcard'
  rw [hsum] at hlt
  simpa only [ncard_coordSlice_eq hn1 A] using hlt

/-- Variant of `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight` phrasing empty slices via
`¬ (...).Nonempty`. -/
theorem sum_Icc_one_sub_cos_mul_ncard_lt_of_not_nonempty_le_two
    {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 11)}
    (hempty : {k : ZMod 11 | ¬ {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k}.Nonempty}.ncard ≤ 2)
    (hsf : A.IsSumFree)
    (hcard : 3 * 11 ^ (n - 1) ≤ A.ncard) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
      (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
        ({x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = (k : ZMod 11)}.ncard : ℝ) <
      11 * (A.ncard : ℝ) / 8 := by
  refine sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight hn ?_ hsf hcard
  simpa only [Set.not_nonempty_iff_eq_empty] using hempty

/-- Variant of `ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight` phrasing the empty-slice
condition as at least nine nonempty first-coordinate slices. -/
theorem sum_Icc_one_sub_cos_mul_ncard_lt_of_nine_le_nonempty
    {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 11)}
    (hnonempty : 9 ≤ {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k}.Nonempty}.ncard)
    (hsf : A.IsSumFree)
    (hcard : 3 * 11 ^ (n - 1) ≤ A.ncard) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
      (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
        ({x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = (k : ZMod 11)}.ncard : ℝ) <
      11 * (A.ncard : ℝ) / 8 := by
  set S : Set (ZMod 11) := {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k}.Nonempty}
  have hcompl : {k : ZMod 11 | ¬ {x ∈ A | x ⟨0, Nat.zero_lt_of_lt hn⟩ = k}.Nonempty} = Sᶜ := rfl
  have hcard_compl : Sᶜ.ncard = 11 - S.ncard := by
    rw [Set.ncard_compl S, Nat.card_zmod]
  refine sum_Icc_one_sub_cos_mul_ncard_lt_of_not_nonempty_le_two hn ?_ hsf hcard
  rw [hcompl, hcard_compl]
  omega

/-! ### 5. Non-vacuity witness in `Fin 2 → ZMod 11` -/

/-- Concrete intended-domain witness in `Fin 2 → ZMod 11` (`n = 2`): the second-coordinate middle
cuboid `A = {x | x 1 ∈ ZMod.iccSet 11 4 7}` is sum-free of cardinality `44 ≥ 33` with zero empty
first-coordinate fibers and satisfies the strict cosine slice bound. -/
theorem exists_sumFree_fin_two_eleven_cosine_bound :
    ∃ A : Set (Fin 2 → ZMod 11),
      A.IsSumFree ∧
      3 * 11 ^ (2 - 1) ≤ A.ncard ∧
      {k : ZMod 11 | {x ∈ A | x 0 = k} = ∅}.ncard = 0 ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 10,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
          ({x ∈ A | x 0 = (k : ZMod 11)}.ncard : ℝ) <
        11 * (A.ncard : ℝ) / 8 := by
  let I : Set (ZMod 11) := ZMod.iccSet 11 ((11 + 1) / 3) ((2 * 11 - 1) / 3)
  let A : Set (Fin 2 → ZMod 11) := {x : Fin 2 → ZMod 11 | x 1 ∈ I}
  have hI_sf : I.IsSumFree := ZMod.isSumFree_iccSet_middle (by decide)
  have hI_card : I.ncard = 4 := ZMod.ncard_iccSet_middle (by decide)
  have hI_ne : I.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let π₁ : (Fin 2 → ZMod 11) →+ ZMod 11 := Pi.evalAddMonoidHom (fun _ ↦ ZMod 11) 1
  have hA_sf : A.IsSumFree := hI_sf.preimage π₁
  have hslice_ne : ∀ k : ZMod 11, {x ∈ A | x 0 = k}.Nonempty := fun k ↦ by
    obtain ⟨c, hc⟩ := hI_ne
    refine ⟨![k, c], hc, rfl⟩
  have hempty_eq : {k : ZMod 11 | {x ∈ A | x 0 = k} = ∅} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ (hslice_ne k).ne_empty hk
  have hempty_zero : {k : ZMod 11 | {x ∈ A | x 0 = k} = ∅}.ncard = 0 := by
    rw [hempty_eq, Set.ncard_empty]
  have hcoord_card : ∀ k : ZMod 11, (coordSlice (by decide : 1 ≤ 2) A k).ncard = 4 := fun k ↦ by
    have heq : coordSlice (by decide : 1 ≤ 2) A k = {y : Fin 1 → ZMod 11 | y 0 ∈ I} := by
      ext y
      have hsucc := ZMod.headTailLinearEquiv_symm_apply_succ 11 (by decide : 1 ≤ 2) (k, y) 0
      change (ZMod.headTailLinearEquiv 11 (by decide : 1 ≤ 2)).symm (k, y) 1 ∈ I ↔ y 0 ∈ I
      simpa using Iff.of_eq (congrArg (· ∈ I) hsucc)
    rw [heq]
    let f : ZMod 11 → (Fin 1 → ZMod 11) := fun c _ ↦ c
    have hinj : Function.Injective f := fun c₁ c₂ h ↦ congrFun h 0
    have himg : f '' I = {y : Fin 1 → ZMod 11 | y 0 ∈ I} := by
      ext y
      refine ⟨fun ⟨c, hc, hcy⟩ ↦ hcy ▸ hc, fun hy ↦ ⟨y 0, hy, ?_⟩⟩
      ext i
      rcases Fin.eq_zero i with rfl
      rfl
    rw [← himg, Set.ncard_image_of_injective _ hinj, hI_card]
  have hA_card : A.ncard = 44 := by
    rw [← sum_ncard_coordSlice_eleven (by decide : 1 ≤ 2) A]
    simp [hcoord_card]
  have hge : 3 * 11 ^ (2 - 1) ≤ A.ncard := by omega
  have hempty_le :
      {k : ZMod 11 | {x ∈ A | x ⟨0, Nat.zero_lt_of_lt (by decide : 2 ≤ 2)⟩ = k} = ∅}.ncard ≤ 2 :=
    hempty_zero.trans_le (by decide)
  refine ⟨A, hA_sf, hge, hempty_zero, ?_⟩
  exact sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight (by decide : 2 ≤ 2)
    hempty_le hA_sf hge

end ZMod

end Papers.arxiv_2408_11232

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Maclaurin

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Symmetric Polynomials, Symmetric Means, and Gårding Cones

This module defines the elementary symmetric polynomials, normalized elementary symmetric means,
Gårding cones, coordinate-deletion decompositions, and constant-shift formulas on `Fin n → ℝ`
studied by Shuqi Hu, Changyu Ren, and Ziyi Wang in *Newton-Maclaurin type inequalities for linear
combinations of elementary symmetric functions* (`arXiv:2410.13913`).

## Main declarations

* **Elementary symmetric sums, means, and Gårding cones**:
  `Papers.arxiv_2410_13913.elemSymm`, `Papers.arxiv_2410_13913.elemSymm_def`,
  `Papers.arxiv_2410_13913.elemSymm_zero`, `Papers.arxiv_2410_13913.elemSymm_one`,
  `Papers.arxiv_2410_13913.elemSymm_self`, `Papers.arxiv_2410_13913.elemSymm_of_gt`,
  `Papers.arxiv_2410_13913.elemSymm_const`, `Papers.arxiv_2410_13913.elemSymm_smul`,
  `Papers.arxiv_2410_13913.elemSymm_nonneg`, `Papers.arxiv_2410_13913.elemSymm_pos`,
  `Papers.arxiv_2410_13913.elemSymm_comp_equiv`,
  `Papers.arxiv_2410_13913.elemSymmMean`, `Papers.arxiv_2410_13913.elemSymmMean_def`,
  `Papers.arxiv_2410_13913.elemSymmMean_eq_esymmSum_div`,
  `Papers.arxiv_2410_13913.mul_choose_elemSymmMean`,
  `Papers.arxiv_2410_13913.elemSymmMean_zero`, `Papers.arxiv_2410_13913.elemSymmMean_one`,
  `Papers.arxiv_2410_13913.elemSymmMean_self`, `Papers.arxiv_2410_13913.elemSymmMean_of_gt`,
  `Papers.arxiv_2410_13913.elemSymmMean_const`, `Papers.arxiv_2410_13913.elemSymmMean_smul`,
  `Papers.arxiv_2410_13913.elemSymmMean_nonneg`, `Papers.arxiv_2410_13913.elemSymmMean_pos`,
  `Papers.arxiv_2410_13913.elemSymmMean_comp_equiv`, `Papers.arxiv_2410_13913.gardingCone`,
  `Papers.arxiv_2410_13913.mem_gardingCone_iff`,
  `Papers.arxiv_2410_13913.mem_gardingCone_iff_elemSymmMean_pos`.
* **Coordinate deletion and two-coordinate decompositions**:
  `Papers.arxiv_2410_13913.elemSymm_succ_succAbove`,
  `Papers.arxiv_2410_13913.elemSymm_pair_tail`,
  `Papers.arxiv_2410_13913.elemSymm_one_pair_tail`,
  `Papers.arxiv_2410_13913.exists_equiv_fin_add_two_of_ne`,
  `Papers.arxiv_2410_13913.elemSymm_pair_decomp_equiv`,
  `Papers.arxiv_2410_13913.elemSymm_one_pair_decomp_equiv`,
  `Papers.arxiv_2410_13913.elemSymm_eq_esymmSum_of_compl_eq_zero`.
* **Constant-shift formulas**:
  `Papers.arxiv_2410_13913.elemSymm_add_const`,
  `Papers.arxiv_2410_13913.elemSymmMean_add_const`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Section 1 (`lines 107–130`): $\sigma_k(x)$ (`Papers.arxiv_2410_13913.elemSymm`), $E_k(x)$
  (`Papers.arxiv_2410_13913.elemSymmMean`), and the Gårding cone $\Gamma_k$
  (`Papers.arxiv_2410_13913.gardingCone`).
* Section 2 (`\label{e2.6}`, `lines 617–622`) and Section 3 (`lines 912–923`): two-coordinate
  deletion identities (`Papers.arxiv_2410_13913.elemSymm_pair_tail`,
  `Papers.arxiv_2410_13913.elemSymm_one_pair_tail`,
  `Papers.arxiv_2410_13913.elemSymm_pair_decomp_equiv`).
* Section 3 (`lines 764–779`): constant-shift expansion $E_k(z + \alpha e)$
  (`Papers.arxiv_2410_13913.elemSymm_add_const`,
  `Papers.arxiv_2410_13913.elemSymmMean_add_const`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13913

/-! ### 1. Elementary symmetric sums, normalized means, and Gårding cones -/

private lemma esymmSum_map_embedding {α β : Type*} (s : Finset α) (e : α ↪ β) (k : ℕ)
    (x : β → ℝ) :
    (s.map e).esymmSum k x = s.esymmSum k (x ∘ e) := by
  rw [Finset.esymmSum_eq_multiset_esymm, Finset.esymmSum_eq_multiset_esymm,
    Finset.map_val, Multiset.map_map]

/-- The `k`-th elementary symmetric polynomial $\sigma_k(x)$ of a tuple `x : Fin n → ℝ`, defined
as `(Finset.univ : Finset (Fin n)).esymmSum k x`. -/
def elemSymm (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Finset.univ.esymmSum k x

theorem elemSymm_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    elemSymm k x = Finset.univ.esymmSum k x := by
  unfold elemSymm; rfl

@[simp]
theorem elemSymm_zero {n : ℕ} (x : Fin n → ℝ) :
    elemSymm 0 x = 1 := by
  simp [elemSymm_def]

@[simp]
theorem elemSymm_one {n : ℕ} (x : Fin n → ℝ) :
    elemSymm 1 x = ∑ i, x i := by
  simp [elemSymm_def]

@[simp]
theorem elemSymm_self {n : ℕ} (x : Fin n → ℝ) :
    elemSymm n x = ∏ i, x i := by
  simpa [elemSymm_def] using Finset.esymmSum_card (Finset.univ : Finset (Fin n)) x

/-- Vanishing of `elemSymm k x` when the degree `k` exceeds the dimension `n`. -/
theorem elemSymm_of_gt {k n : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    elemSymm k x = 0 := by
  rw [elemSymm_def]
  exact Finset.esymmSum_of_gt Finset.univ (by simpa using hk) x

@[simp]
theorem elemSymm_const (k : ℕ) {n : ℕ} (c : ℝ) :
    elemSymm k (fun _ : Fin n ↦ c) = (Nat.choose n k : ℝ) * c ^ k := by
  simp [elemSymm_def]

@[simp]
theorem elemSymm_smul (k : ℕ) {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    elemSymm k (c • x) = c ^ k * elemSymm k x := by
  rw [elemSymm_def, elemSymm_def, Finset.esymmSum_smul]

/-- Congruence of `elemSymm k` under pointwise equality of tuples. -/
theorem elemSymm_congr (k : ℕ) {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i = y i) :
    elemSymm k x = elemSymm k y := by
  rw [show x = y from funext h]

/-- Nonnegativity of `elemSymm k x` on the nonnegative orthant. -/
theorem elemSymm_nonneg (k : ℕ) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ elemSymm k x := by
  rw [elemSymm_def]
  exact Finset.esymmSum_nonneg Finset.univ k fun i _ ↦ hx i

/-- Strict positivity of `elemSymm k x` on the positive orthant for `k ≤ n`. -/
theorem elemSymm_pos {k n : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < elemSymm k x := by
  rw [elemSymm_def]
  exact Finset.esymmSum_pos Finset.univ (by simpa using hk) fun i _ ↦ hx i

/-- Permutation and reindexing invariance of `elemSymm` along an equivalence `Fin m ≃ Fin n`. -/
theorem elemSymm_comp_equiv (k : ℕ) {m n : ℕ} (x : Fin n → ℝ) (e : Fin m ≃ Fin n) :
    elemSymm k (x ∘ e) = elemSymm k x := by
  have hmap : (Finset.univ : Finset (Fin m)).map e.toEmbedding = Finset.univ := by
    ext j
    simp only [Finset.mem_map_equiv, Finset.mem_univ]
  have hemb := esymmSum_map_embedding (Finset.univ : Finset (Fin m)) e.toEmbedding k x
  rw [hmap] at hemb
  simpa [elemSymm_def] using hemb.symm

/-- The `k`-th normalized elementary symmetric mean $E_k(x) = \sigma_k(x) / \binom{n}{k}$ of a
tuple `x : Fin n → ℝ`. -/
noncomputable def elemSymmMean (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  elemSymm k x / (Nat.choose n k : ℝ)

theorem elemSymmMean_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    elemSymmMean k x = elemSymm k x / (Nat.choose n k : ℝ) := by
  unfold elemSymmMean; rfl

/-- Direct expression of `elemSymmMean` as `Finset.univ.esymmSum k x / n.choose k`. -/
theorem elemSymmMean_eq_esymmSum_div (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    elemSymmMean k x = Finset.univ.esymmSum k x / (Nat.choose n k : ℝ) := by
  rw [elemSymmMean_def, elemSymm_def]

/-- Clearing the binomial denominator `(Nat.choose n k : ℝ)` from `elemSymmMean k x` for `k ≤ n`.
-/
theorem mul_choose_elemSymmMean {k n : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    (Nat.choose n k : ℝ) * elemSymmMean k x = elemSymm k x := by
  rw [elemSymmMean_def]
  have hpos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  exact mul_div_cancel₀ _ hpos.ne'

@[simp]
theorem elemSymmMean_zero {n : ℕ} (x : Fin n → ℝ) :
    elemSymmMean 0 x = 1 := by
  simp [elemSymmMean_def]

/-- Evaluation of the first elementary symmetric mean as the arithmetic mean for `1 ≤ n`. -/
theorem elemSymmMean_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    elemSymmMean 1 x = (∑ i, x i) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hn_ne, ← elemSymm_one]
  simpa [mul_comm] using mul_choose_elemSymmMean hn x

@[simp]
theorem elemSymmMean_self {n : ℕ} (x : Fin n → ℝ) :
    elemSymmMean n x = ∏ i, x i := by
  simp [elemSymmMean_def]

/-- Vanishing of `elemSymmMean k x` when `n < k`. -/
theorem elemSymmMean_of_gt {k n : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    elemSymmMean k x = 0 := by
  rw [elemSymmMean_def, elemSymm_of_gt hk, zero_div]

/-- Evaluation of `elemSymmMean k` on the constant tuple `fun _ ↦ c` for `k ≤ n`. -/
theorem elemSymmMean_const {k n : ℕ} (hk : k ≤ n) (c : ℝ) :
    elemSymmMean k (fun _ : Fin n ↦ c) = c ^ k := by
  have hch_ne : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [elemSymmMean_def, elemSymm_const, mul_div_cancel_left₀ _ hch_ne]

@[simp]
theorem elemSymmMean_smul (k : ℕ) {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    elemSymmMean k (c • x) = c ^ k * elemSymmMean k x := by
  rw [elemSymmMean_def, elemSymmMean_def, elemSymm_smul, mul_div_assoc]

/-- Nonnegativity of `elemSymmMean k x` on the nonnegative orthant. -/
theorem elemSymmMean_nonneg (k : ℕ) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ elemSymmMean k x := by
  rw [elemSymmMean_def]
  exact div_nonneg (elemSymm_nonneg k hx) (Nat.cast_nonneg _)

/-- Strict positivity of `elemSymmMean k x` on the positive orthant for `k ≤ n`. -/
theorem elemSymmMean_pos {k n : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < elemSymmMean k x := by
  rw [elemSymmMean_def]
  exact div_pos (elemSymm_pos hk hx) (Nat.cast_pos.mpr (Nat.choose_pos hk))

/-- Permutation invariance of `elemSymmMean` under `e : Fin n ≃ Fin n`. -/
theorem elemSymmMean_comp_equiv (k : ℕ) {n : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    elemSymmMean k (x ∘ e) = elemSymmMean k x := by
  rw [elemSymmMean_def, elemSymmMean_def, elemSymm_comp_equiv]

/-- The `k`-th Gårding cone $\Gamma_k \subseteq \mathbb{R}^n$, consisting of tuples `x` whose
elementary symmetric polynomials $\sigma_1(x), \dots, \sigma_k(x)$ are strictly positive. -/
def gardingCone (k n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j, 1 ≤ j → j ≤ k → 0 < elemSymm j x}

@[simp, grind =]
theorem mem_gardingCone_iff {k n : ℕ} {x : Fin n → ℝ} :
    x ∈ gardingCone k n ↔ ∀ j, 1 ≤ j → j ≤ k → 0 < elemSymm j x := by
  unfold gardingCone; simp

/-- Characterization of membership in `gardingCone k n` via strict positivity of the normalized
means `elemSymmMean j x` for `1 ≤ j ≤ k` when `k ≤ n`. -/
theorem mem_gardingCone_iff_elemSymmMean_pos {k n : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} :
    x ∈ gardingCone k n ↔ ∀ j, 1 ≤ j → j ≤ k → 0 < elemSymmMean j x := by
  rw [mem_gardingCone_iff]
  refine ⟨fun h j hj₁ hj₂ ↦ ?_, fun h j hj₁ hj₂ ↦ ?_⟩
  · rw [elemSymmMean_def]
    exact div_pos (h j hj₁ hj₂) (Nat.cast_pos.mpr (Nat.choose_pos (hj₂.trans hk)))
  · have hch_pos : (0 : ℝ) < Nat.choose n j :=
      Nat.cast_pos.mpr (Nat.choose_pos (hj₂.trans hk))
    rw [← mul_choose_elemSymmMean (hj₂.trans hk) x]
    exact mul_pos hch_pos (h j hj₁ hj₂)

/-! ### 2. Coordinate deletion and two-coordinate decompositions -/

private lemma univ_map_succAboveEmb {n : ℕ} (p : Fin (n + 1)) :
    (Finset.univ : Finset (Fin n)).map p.succAboveEmb = Finset.univ.erase p := by
  ext q
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.succAboveEmb_apply,
    Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.succAbove_ne p i, trivial⟩
  · rintro ⟨hq, _⟩
    exact Fin.exists_succAbove_eq hq

/-- Single-coordinate deletion identity for `elemSymm (k + 1) x` along `p : Fin (n + 1)`. -/
theorem elemSymm_succ_succAbove (k : ℕ) {n : ℕ} (x : Fin (n + 1) → ℝ) (p : Fin (n + 1)) :
    elemSymm (k + 1) x =
      elemSymm (k + 1) (x ∘ p.succAbove) + x p * elemSymm k (x ∘ p.succAbove) := by
  rw [elemSymm_def, elemSymm_def, elemSymm_def,
    Finset.esymmSum_erase (Finset.mem_univ p) k x,
    ← univ_map_succAboveEmb p, esymmSum_map_embedding, esymmSum_map_embedding]
  simp only [Fin.coe_succAboveEmb]

/-- Two-coordinate deletion identity expanding `elemSymm k x` on `Fin (n + 2)` in terms of `x 0`,
`x 1`, and the tail tuple `fun i : Fin n ↦ x i.succ.succ` for `2 ≤ k`. -/
theorem elemSymm_pair_tail {k n : ℕ} (hk : 2 ≤ k) (x : Fin (n + 2) → ℝ) :
    elemSymm k x =
      elemSymm k (fun i : Fin n ↦ x i.succ.succ) +
      (x 0 + x 1) * elemSymm (k - 1) (fun i : Fin n ↦ x i.succ.succ) +
      x 0 * x 1 * elemSymm (k - 2) (fun i : Fin n ↦ x i.succ.succ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 := elemSymm_succ_succAbove (m + 1) x 0
  simp only [Fin.succAbove_zero] at h1
  have h2 := elemSymm_succ_succAbove (m + 1) (x ∘ Fin.succ) 0
  have h3 := elemSymm_succ_succAbove m (x ∘ Fin.succ) 0
  simp only [Fin.succAbove_zero, Function.comp_def, Fin.succ_zero_eq_one] at h2 h3
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  rw [h1]
  simp only [Function.comp_def]
  rw [h2, h3]
  ring

/-- Degree-one two-coordinate deletion identity on `Fin (n + 2)`. -/
theorem elemSymm_one_pair_tail {n : ℕ} (x : Fin (n + 2) → ℝ) :
    elemSymm 1 x = elemSymm 1 (fun i : Fin n ↦ x i.succ.succ) + (x 0 + x 1) := by
  have h1 := elemSymm_succ_succAbove 0 x 0
  have h2 := elemSymm_succ_succAbove 0 (x ∘ Fin.succ) 0
  simp only [Fin.succAbove_zero, Function.comp_def, Fin.succ_zero_eq_one, elemSymm_zero,
    mul_one] at h1 h2
  linarith

/-- Any pair of distinct indices `i ≠ j` in `Fin (n + 2)` can be moved to `0` and `1` by a
permutation `e : Fin (n + 2) ≃ Fin (n + 2)`. -/
theorem exists_equiv_fin_add_two_of_ne {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ e : Fin (n + 2) ≃ Fin (n + 2), e 0 = i ∧ e 1 = j := by
  classical
  let e₁ : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 i
  let j' : Fin (n + 2) := e₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    apply hij
    have := congrArg e₁ h
    simpa [j', e₁] using this.symm
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp)
  let e₂ : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 1 j'
  refine ⟨e₂.trans e₁, ?_, ?_⟩
  · simp [e₁, e₂, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm]
  · simp [e₁, e₂, j']

/-- General two-coordinate decomposition of `elemSymm k x` (`2 ≤ k`) along a permutation
`e : Fin (n + 2) ≃ Fin (n + 2)`, isolating `x (e 0)` and `x (e 1)` from the `n`-coordinate
restriction `fun r : Fin n ↦ x (e r.succ.succ)`. -/
theorem elemSymm_pair_decomp_equiv {k n : ℕ} (hk : 2 ≤ k) (x : Fin (n + 2) → ℝ)
    (e : Fin (n + 2) ≃ Fin (n + 2)) :
    elemSymm k x =
      elemSymm k (fun r : Fin n ↦ x (e r.succ.succ)) +
      (x (e 0) + x (e 1)) * elemSymm (k - 1) (fun r : Fin n ↦ x (e r.succ.succ)) +
      x (e 0) * x (e 1) * elemSymm (k - 2) (fun r : Fin n ↦ x (e r.succ.succ)) := by
  rw [← elemSymm_comp_equiv k x e]
  exact elemSymm_pair_tail hk (x ∘ e)

/-- Degree-one two-coordinate decomposition of `elemSymm 1 x` along a permutation
`e : Fin (n + 2) ≃ Fin (n + 2)`. -/
theorem elemSymm_one_pair_decomp_equiv {n : ℕ} (x : Fin (n + 2) → ℝ)
    (e : Fin (n + 2) ≃ Fin (n + 2)) :
    elemSymm 1 x = elemSymm 1 (fun r : Fin n ↦ x (e r.succ.succ)) + (x (e 0) + x (e 1)) := by
  rw [← elemSymm_comp_equiv 1 x e]
  exact elemSymm_one_pair_tail (x ∘ e)

/-- Restriction of `elemSymm j y` to a subset `T : Finset (Fin n)` outside which `y` vanishes. -/
theorem elemSymm_eq_esymmSum_of_compl_eq_zero (j : ℕ) {n : ℕ} (T : Finset (Fin n))
    {y : Fin n → ℝ} (hy : ∀ i ∉ T, y i = 0) :
    elemSymm j y = T.esymmSum j y := by
  rw [elemSymm_def, Finset.esymmSum_def, Finset.esymmSum_def]
  symm
  refine Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ T)) fun U hU hnot ↦ ?_
  have hcard : U.card = j := (Finset.mem_powersetCard.mp hU).2
  have hnsub : ¬U ⊆ T := fun hsub ↦ hnot (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
  obtain ⟨i, hiU, hiT⟩ := Finset.not_subset.mp hnsub
  exact Finset.prod_eq_zero hiU (hy i hiT)

/-! ### 3. Constant-shift formulas for `elemSymm` and `elemSymmMean` -/

/-- Expansion of `elemSymm k (fun i ↦ x i + c)` in powers of the shift `c` for `k ≤ n`. -/
theorem elemSymm_add_const {k n : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (c : ℝ) :
    elemSymm k (fun i ↦ x i + c) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (n - j) (k - j) : ℝ) * c ^ (k - j) * elemSymm j x := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : m ≤ n := by omega
      let x' : Fin n → ℝ := x ∘ Fin.succ
      have hdel := elemSymm_succ_succAbove m (fun i ↦ x i + c) 0
      simp only [Fin.succAbove_zero] at hdel
      have hcomp : (fun i ↦ x i + c) ∘ Fin.succ = fun i ↦ x' i + c := rfl
      rw [hcomp] at hdel
      have hA : elemSymm (m + 1) (fun i ↦ x' i + c) =
          (∑ j ∈ Finset.range (m + 1),
            (Nat.choose (n - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') +
            elemSymm (m + 1) x' := by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rw [elemSymm_of_gt (Nat.lt_succ_self m), elemSymm_of_gt (Nat.lt_succ_self m), add_zero]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hchoose : Nat.choose (m - j) (m + 1 - j) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose]
        · rw [ih hlt x', Finset.sum_range_succ]
          simp
      have hB : c * elemSymm m (fun i ↦ x' i + c) =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (n - j) (m - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x' := by
        rw [ih hm x', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : m + 1 - j = m - j + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hAB : elemSymm (m + 1) (fun i ↦ x' i + c) + c * elemSymm m (fun i ↦ x' i + c) =
          (Nat.choose (n + 1) (m + 1) : ℝ) * c ^ (m + 1) +
            ∑ l ∈ Finset.range (m + 1),
              (Nat.choose (n - l) (m - l) : ℝ) * c ^ (m - l) * elemSymm (l + 1) x' := by
        rw [hA, hB]
        have hsum_pascal :
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') +
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') =
            ∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n + 1 - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x' := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hnj : n + 1 - j = n - j + 1 := by omega
          have hmj : m + 1 - j = m - j + 1 := by omega
          rw [hnj, hmj, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have hassoc :
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') +
              elemSymm (m + 1) x' +
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') =
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x' +
            ∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n - j) (m - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') +
              elemSymm (m + 1) x' := by ring
        rw [hassoc, hsum_pascal]
        have hfull :
            (∑ j ∈ Finset.range (m + 1),
              (Nat.choose (n + 1 - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x') +
              elemSymm (m + 1) x' =
            ∑ j ∈ Finset.range (m + 2),
              (Nat.choose (n + 1 - j) (m + 1 - j) : ℝ) * c ^ (m + 1 - j) * elemSymm j x' := by
          symm
          rw [Finset.sum_range_succ]
          simp
        rw [hfull, Finset.sum_range_succ']
        simp [add_comm]
      have hC : x 0 * elemSymm m (fun i ↦ x' i + c) =
          ∑ l ∈ Finset.range (m + 1),
            (Nat.choose (n - l) (m - l) : ℝ) * c ^ (m - l) * (x 0 * elemSymm l x') := by
        rw [ih hm x', Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hsplit : elemSymm (m + 1) (fun i ↦ x i + c) =
          (elemSymm (m + 1) (fun i ↦ x' i + c) + c * elemSymm m (fun i ↦ x' i + c)) +
            x 0 * elemSymm m (fun i ↦ x' i + c) := by
        linarith [hdel]
      rw [hsplit, hAB, hC, add_assoc, ← Finset.sum_add_distrib]
      have hcomb :
          (∑ l ∈ Finset.range (m + 1),
            ((Nat.choose (n - l) (m - l) : ℝ) * c ^ (m - l) * elemSymm (l + 1) x' +
              (Nat.choose (n - l) (m - l) : ℝ) * c ^ (m - l) * (x 0 * elemSymm l x'))) =
          ∑ l ∈ Finset.range (m + 1),
            (Nat.choose (n - l) (m - l) : ℝ) * c ^ (m - l) * elemSymm (l + 1) x := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsucc := elemSymm_succ_succAbove l x 0
        simp only [Fin.succAbove_zero] at hsucc
        have hx' : x ∘ Fin.succ = x' := rfl
        rw [hx'] at hsucc
        rw [← mul_add, ← hsucc]
      rw [hcomb]
      symm
      rw [Finset.sum_range_succ']
      simp [add_comm]

/-- Binomial shift identity for normalized elementary symmetric means (`k ≤ n`):
$E_k(x + c e) = \sum_{j=0}^k \binom{k}{j} c^{k - j} E_j(x)$. -/
theorem elemSymmMean_add_const {k n : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (c : ℝ) :
    elemSymmMean k (fun i ↦ x i + c) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * c ^ (k - j) * elemSymmMean j x := by
  have hch_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  apply mul_left_cancel₀ hch_pos.ne'
  rw [mul_choose_elemSymmMean hk, elemSymm_add_const hk x c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjn : j ≤ n := hjk.trans hk
  have hmul : (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) =
      (Nat.choose n j : ℝ) * (Nat.choose (n - j) (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul hjk
  symm
  calc
    (Nat.choose n k : ℝ) * ((Nat.choose k j : ℝ) * c ^ (k - j) * elemSymmMean j x)
        = ((Nat.choose n k : ℝ) * (Nat.choose k j : ℝ)) * c ^ (k - j) * elemSymmMean j x := by
          ring
    _ = (Nat.choose (n - j) (k - j) : ℝ) * c ^ (k - j) *
          ((Nat.choose n j : ℝ) * elemSymmMean j x) := by
          rw [hmul]
          ring
    _ = (Nat.choose (n - j) (k - j) : ℝ) * c ^ (k - j) * elemSymm j x := by
          rw [mul_choose_elemSymmMean hjn x]

end Papers.arxiv_2410_13913

end

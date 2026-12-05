module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid M. Shaikh, Rupali S. Jain, B.
   Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A. Maqbol, "A new approach to construct
   minimal linear codes over $\mathbb{F}_{3}$", arXiv:2404.06768 (v1),
   https://arxiv.org/abs/2404.06768. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PartialSpread
public import PaperLib.InformationTheory.Coding.WalshCode
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Ternary Linear Codes from Ternary Functions on Partial Spreads

This module formalizes Section 3 of Shaikh, Jain, Reddy, Patil, and Maqbol, *"A new approach to
construct minimal linear codes over $\mathbb{F}_3$"* (`arXiv:2404.06768v1`), constructing a
family of $[3^n - 1, n + 1]$ ternary minimal linear codes $\mathscr{C}_f$ from partial
$t$-spreads in $\mathbb{F}_3^n$ ($n = 2t \ge 6$) that violate the Ashikhmin–Barg sufficient
condition when $s \le 3^{t-2}$.

## Main declarations

* `Papers.arxiv_2404_06768.partialSpread_order_le`: order bound $\nu \le 3^t + 1$ in
  $\mathbb{F}_3^{2t}$.
* `Papers.arxiv_2404_06768.pairwiseSpreadFun`,
  `Papers.arxiv_2404_06768.two_mul_pairwiseSpreadFun`,
  `Papers.arxiv_2404_06768.two_smul_pairwiseSpreadFun`: pairwise spread ternary function
  $f_{ij}$ and symmetry $2 f_{ij} = f_{ji}$.
* `Papers.arxiv_2404_06768.ternarySpreadFun`,
  `Papers.arxiv_2404_06768.ternarySpreadFun_neg`,
  `Papers.arxiv_2404_06768.ternarySpreadFun_not_linear`: combined ternary function $f$ on $2s$
  partial spread subspaces, evenness, and nonlinearity.
* `Papers.arxiv_2404_06768.dotProduct_fiber_card`,
  `Papers.arxiv_2404_06768.disjoint_euclideanDual_of_complementary`: hyperplane fiber
  equipartition and Euclidean dual disjointness.
* `Papers.arxiv_2404_06768.ternarySpreadFun_walsh_re`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_length`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_finrank`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_weightDistribution`: Walsh transform evaluation,
  code parameters, and exact weight distribution.
* `Papers.arxiv_2404_06768.ternarySpreadFun_walsh_sum_ne`,
  `Papers.arxiv_2404_06768.ternarySpreadFun_walsh_diff_ne`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_isMinimalCode`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_minDist_eq`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_maxNonzeroWeight_eq`,
  `Papers.arxiv_2404_06768.ternarySpreadCode_violates_ashikhminBarg`: $1$-minimality and
  Ashikhmin–Barg violation.
* `Papers.arxiv_2404_06768.desarguesianSpreadThreeSix`,
  `Papers.arxiv_2404_06768.desarguesianTernarySpreadFun`,
  `Papers.arxiv_2404_06768.desarguesianTernarySpreadCode`,
  `Papers.arxiv_2404_06768.desarguesianTernarySpreadCode_parameters`: concrete $[728, 7, 104]_3$
  instance from the Desarguesian $3$-spread in $\mathbb{F}_3^6$.

## Source correspondence

* `construnction_of_codes_over_Ternary_functions.tex`
  (`arXiv:2404.06768v1`, Section 3):
  * Section 3, line 131 ($\nu \le 3^t + 1$): `partialSpread_order_le`.
  * Section 3, lines 132–140 ($f_{ij}$ and $2f_{ij} = f_{ji}$): `pairwiseSpreadFun`,
    `pairwiseSpreadFun_def`, `pairwiseSpreadFun_zero`, `pairwiseSpreadFun_of_mem_left`,
    `pairwiseSpreadFun_of_mem_right`, `pairwiseSpreadFun_of_notMem`,
    `two_mul_pairwiseSpreadFun`, `two_smul_pairwiseSpreadFun`.
  * Equation `\label{eq4.1}` (lines 141–144): `ternarySpreadFun`, `ternarySpreadFun_def`,
    `ternarySpreadFun_zero`, `ternarySpreadFun_of_mem_first`, `ternarySpreadFun_of_mem_second`,
    `ternarySpreadFun_of_notMem`, `ternarySpreadFun_neg`, `ternarySpreadFun_not_linear`.
  * Theorem 3.1 (`\label{5.1}`, lines 146–155): `dotProduct_fiber_card`.
  * Remark 3.2 (`\label{remark}`, lines 156–161): `disjoint_euclideanDual_of_complementary`.
  * Theorem 3.3 (`\label{3.1}` and Table 2 `\label{table2}`, lines 163–236):
    `ternarySpreadFun_walsh_re`, `ternarySpreadCode_length`, `ternarySpreadCode_finrank`,
    `ternarySpreadCode_weightDistribution`, `ternarySpreadCode_weights_lt`,
    `ternarySpreadCode_weightDistribution_zero`, `ternarySpreadCode_weightDistribution_two_mul_s`,
    `ternarySpreadCode_weightDistribution_three_pow_sub_sub`,
    `ternarySpreadCode_weightDistribution_three_pow_sub`,
    `ternarySpreadCode_weightDistribution_three_pow_sub_add`,
    `ternarySpreadCode_weightDistribution_of_ne`.
  * Lemma 3.4 (`\label{3.2}`, lines 238–274): `ternarySpreadFun_walsh_sum_ne`.
  * Lemma 3.5 (`\label{3.3}`, lines 275–320): `ternarySpreadFun_walsh_diff_ne`.
  * Theorem 3.6 (lines 321–334): `ternarySpreadCode_isMinimalCode`,
    `ternarySpreadCode_minDist_eq`, `ternarySpreadCode_maxNonzeroWeight_eq`,
    `ternarySpreadCode_violates_ashikhminBarg`.
  * Intended-domain instantiation ($n = 6, t = 3, s = 2$): `desarguesianSpreadThreeSix`,
    `desarguesianTernarySpreadFun`, `desarguesianTernarySpreadCode`,
    `desarguesianTernarySpreadCode_parameters`.

## Formalization Notes

* **Swapped multiplicities in Table 2 (Theorem 3.3, `arXiv:2404.06768v1`)**:
  Table 2 lists multiplicity $4s(3^t - 1)$ for weight $3^n - 3^{n-1} - 2s$ and multiplicity
  $2(3^t + 1 - 2s)(3^t - 1)$ for weight $3^n - 3^{n-1} + 3^t - 2s$. Since $|\mathcal{A}| = 2s$
  and the dual subspaces $W_i^\perp$ ($i \in \mathcal{A}$) are pairwise disjoint of dimension $t$
  (Remark 3.2), the $2s(3^t - 1)$ vectors in
  $\bigcup_{i \in \mathcal{A}} (W_i^\perp \setminus \{0\})$
  yield weight $3^n - 3^{n-1} + 3^t - 2s$ with multiplicity $4s(3^t - 1)$, while the
  $(3^t + 1 - 2s)(3^t - 1)$ nonzero vectors outside $\bigcup_{i \in \mathcal{A}} W_i^\perp$
  yield weight $3^n - 3^{n-1} - 2s$ with multiplicity $2(3^t + 1 - 2s)(3^t - 1)$. When
  $s = 3^{t-1}$ ($t \ge 2$), $2s(3^t - 1) = 3^n - 3^{n-1} - 2s$, so
  `ternarySpreadCode_weightDistribution` states the general sum-of-indicators formula for all
  $k \in \mathbb{N}$ and separates the five distinct nonzero multiplicities under $s \le 3^{t-2}$
  and $n \ge 6$.
* **Code length in Theorem 3.6 (`arXiv:2404.06768v1`)**: Theorem 3.6 writes $[2^n - 1, n + 1]$ in
  place of $[3^n - 1, n + 1]$ for the evaluation code over $\mathbb{F}_3^n \setminus \{0\}$.
* **Auxiliary subspace $W_{i_{2s+1}}$ in Case II of Theorem 3.3 (`arXiv:2404.06768v1`)**:
  Case II chooses $j \notin \mathcal{A}$ with $w \in W_j^\perp$, which need not exist when
  $\nu = 2s < 3^t + 1$; direct character summation proves $\hat{f}(w) = 3s$ for all $\nu \ge 2s$.
* **Minor typographical slips in Section 3 proofs (`arXiv:2404.06768v1`)**: Theorem 3.3 writes
  $(3^{t-1} - 1)\zeta_3^2$ for $(3^t - 1)\zeta_3^2$ in Case I and $1 - \mathbf{w}\cdot\mathbf{x}$
  for $-\mathbf{w}\cdot\mathbf{x}$ in Case III; Lemma 3.4 (Case II(b)) writes $-\frac{3^t + 1}{2}$
  for $-\frac{3^{t+1}}{2}$.
-/

@[expose] public section

namespace TauCeti
export PaperLib.InformationTheory.Cryptography (maxNonzeroWeight)
end TauCeti

namespace Papers.arxiv_2404_06768

open Finset

/-! ### 1. Partial Spread Order Bound and Pairwise Ternary Functions -/

section PairwiseAndCombined

/-- **Partial spread order bound**: in $\mathbb{F}_3^n$ with $n = 2t$ and $t \ge 1$, every
partial $t$-spread family indexed by `Fin ν` satisfies $\nu \le 3^t + 1$. -/
theorem partialSpread_order_le {n t ν : ℕ} (hn : n = 2 * t) (ht : 1 ≤ t)
    {W : Fin ν → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W) : ν ≤ 3 ^ t + 1 := by
  have h := hW.card_le ht ((Module.finrank_fin_fun (ZMod 3)).trans hn)
  simpa [Nat.card_zmod] using h

/-- The pairwise ternary function $f_{ij} : \mathbb{F}_3^n \to \mathbb{F}_3$ attached to two
subspaces $W_i, W_j \le \mathbb{F}_3^n$, taking value $1$ on $W_i \setminus \{0\}$, $2$ on
$W_j \setminus \{0\}$ (when $W_i \cap W_j = \{0\}$), and $0$ otherwise. -/
noncomputable def pairwiseSpreadFun {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i j : κ) (x : Fin n → ZMod 3) : ZMod 3 := by
  classical
  exact if x = 0 then 0 else if x ∈ W i then 1 else if x ∈ W j then 2 else 0

/-- Definitional expansion of `pairwiseSpreadFun`. -/
theorem pairwiseSpreadFun_def {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i j : κ) (x : Fin n → ZMod 3) :
    pairwiseSpreadFun W i j x =
      by classical
         exact if x = 0 then 0 else if x ∈ W i then 1 else if x ∈ W j then 2 else 0 := rfl

/-- Evaluation of `pairwiseSpreadFun` at the origin $0 \in \mathbb{F}_3^n$. -/
@[simp, grind =]
theorem pairwiseSpreadFun_zero {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ} :
    pairwiseSpreadFun W i j 0 = 0 := by classical simp [pairwiseSpreadFun_def]

/-- Evaluation of `pairwiseSpreadFun` on a nonzero vector $x \in W_i \setminus \{0\}$. -/
theorem pairwiseSpreadFun_of_mem_left {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ} {x : Fin n → ZMod 3}
    (hx : x ∈ W i) (hx0 : x ≠ 0) : pairwiseSpreadFun W i j x = 1 := by
  classical simp [pairwiseSpreadFun_def, hx, hx0]

/-- Evaluation of `pairwiseSpreadFun` on a nonzero vector $x \in W_j \setminus \{0\}$ when
$W_i$ and $W_j$ are disjoint. -/
theorem pairwiseSpreadFun_of_mem_right {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ}
    (hdisj : Disjoint (W i) (W j)) {x : Fin n → ZMod 3} (hx : x ∈ W j) (hx0 : x ≠ 0) :
    pairwiseSpreadFun W i j x = 2 := by
  classical
  have hnot : x ∉ W i := fun hxi ↦ hx0 (Submodule.disjoint_def.mp hdisj x hxi hx)
  simp [pairwiseSpreadFun_def, hnot, hx, hx0]

/-- Evaluation of `pairwiseSpreadFun` outside $W_i \cup W_j$. -/
theorem pairwiseSpreadFun_of_notMem {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ} {x : Fin n → ZMod 3}
    (hxi : x ∉ W i) (hxj : x ∉ W j) : pairwiseSpreadFun W i j x = 0 := by
  classical simp [pairwiseSpreadFun_def, hxi, hxj]

/-- Symmetry identity $2 f_{ij}(x) = f_{ji}(x)$ in $\mathbb{F}_3$ whenever $W_i$ and $W_j$ are
disjoint. -/
theorem two_mul_pairwiseSpreadFun {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ}
    (hdisj : Disjoint (W i) (W j)) (x : Fin n → ZMod 3) :
    2 * pairwiseSpreadFun W i j x = pairwiseSpreadFun W j i x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · by_cases hxi : x ∈ W i
    · rw [pairwiseSpreadFun_of_mem_left hxi hx0,
        pairwiseSpreadFun_of_mem_right hdisj.symm hxi hx0]; decide
    · by_cases hxj : x ∈ W j
      · rw [pairwiseSpreadFun_of_mem_right hdisj hxj hx0,
          pairwiseSpreadFun_of_mem_left hxj hx0]; decide
      · rw [pairwiseSpreadFun_of_notMem hxi hxj, pairwiseSpreadFun_of_notMem hxj hxi, mul_zero]

/-- Function-level scalar multiplication form $(2 : \mathbb{F}_3) \cdot f_{ij} = f_{ji}$ whenever
$W_i$ and $W_j$ are disjoint. -/
theorem two_smul_pairwiseSpreadFun {n : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {i j : κ}
    (hdisj : Disjoint (W i) (W j)) :
    (2 : ZMod 3) • pairwiseSpreadFun W i j = pairwiseSpreadFun W j i :=
  funext (two_mul_pairwiseSpreadFun hdisj)

/-- The combined ternary function $f(x) = \sum_{k=1}^s f_{i_k i_{s+k}}(x)$ on $\mathbb{F}_3^n$
attached to an injective $2s$-tuple `idx : Fin (2 * s) → κ` of subspaces from $W$. -/
noncomputable def ternarySpreadFun {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3))
    (idx : Fin (2 * s) → κ) (x : Fin n → ZMod 3) : ZMod 3 :=
  ∑ k : Fin s, pairwiseSpreadFun W (idx ⟨k.1, by omega⟩) (idx ⟨s + k.1, by omega⟩) x

/-- Definitional expansion of `ternarySpreadFun`. -/
theorem ternarySpreadFun_def {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3))
    (idx : Fin (2 * s) → κ) (x : Fin n → ZMod 3) :
    ternarySpreadFun W idx x =
      ∑ k : Fin s, pairwiseSpreadFun W (idx ⟨k.1, by omega⟩) (idx ⟨s + k.1, by omega⟩) x := rfl

/-- Evaluation of `ternarySpreadFun` at the origin $0 \in \mathbb{F}_3^n$. -/
@[simp, grind =]
theorem ternarySpreadFun_zero {n s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {idx : Fin (2 * s) → κ} :
    ternarySpreadFun W idx 0 = 0 := by simp [ternarySpreadFun_def]

private lemma notMem_of_disjoint_idx {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {a b : Fin (2 * s)} (hab : a.1 ≠ b.1) {x : Fin n → ZMod 3}
    (hx : x ∈ W (idx b)) (hx0 : x ≠ 0) : x ∉ W (idx a) :=
  fun hxa ↦ hx0 (Submodule.disjoint_def.mp
    (hW.2.1 (hidx.ne (Fin.mk.inj_iff.ne.mpr hab))) x hxa hx)

/-- Evaluation of `ternarySpreadFun` on a nonzero vector $x \in W_{i_k} \setminus \{0\}$ in the
first half ($1 \le k \le s$) of the selected partial spread subspaces. -/
theorem ternarySpreadFun_of_mem_first {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    (k : Fin s) {x : Fin n → ZMod 3} (hx : x ∈ W (idx ⟨k.1, by omega⟩)) (hx0 : x ≠ 0) :
    ternarySpreadFun W idx x = 1 := by
  rw [ternarySpreadFun_def, Finset.sum_eq_single k]
  · exact pairwiseSpreadFun_of_mem_left hx hx0
  · intro m _ hmk
    have hval : m.1 ≠ k.1 := Fin.val_ne_of_ne hmk
    exact pairwiseSpreadFun_of_notMem
      (notMem_of_disjoint_idx hW hidx (by dsimp; omega) hx hx0)
      (notMem_of_disjoint_idx hW hidx (by dsimp; omega) hx hx0)
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Evaluation of `ternarySpreadFun` on a nonzero vector $x \in W_{i_{s+k}} \setminus \{0\}$ in
the second half ($1 \le k \le s$) of the selected partial spread subspaces. -/
theorem ternarySpreadFun_of_mem_second {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    (k : Fin s) {x : Fin n → ZMod 3} (hx : x ∈ W (idx ⟨s + k.1, by omega⟩)) (hx0 : x ≠ 0) :
    ternarySpreadFun W idx x = 2 := by
  rw [ternarySpreadFun_def, Finset.sum_eq_single k]
  · exact pairwiseSpreadFun_of_mem_right
      (hW.2.1 (hidx.ne (Fin.mk.inj_iff.ne.mpr (by omega)))) hx hx0
  · intro m _ hmk
    have hval : m.1 ≠ k.1 := Fin.val_ne_of_ne hmk
    exact pairwiseSpreadFun_of_notMem
      (notMem_of_disjoint_idx hW hidx (by dsimp; omega) hx hx0)
      (notMem_of_disjoint_idx hW hidx (by dsimp; omega) hx hx0)
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Evaluation of `ternarySpreadFun` outside all $2s$ selected subspaces $W_{i_r}$. -/
theorem ternarySpreadFun_of_notMem {n s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    {idx : Fin (2 * s) → κ} {x : Fin n → ZMod 3}
    (hx : ∀ r : Fin (2 * s), x ∉ W (idx r)) : ternarySpreadFun W idx x = 0 := by
  rw [ternarySpreadFun_def]
  exact Finset.sum_eq_zero fun k _ ↦
    pairwiseSpreadFun_of_notMem (hx ⟨k.1, by omega⟩) (hx ⟨s + k.1, by omega⟩)

/-- Evenness symmetry $f(-x) = f(x)$ of `ternarySpreadFun`. -/
@[simp]
theorem ternarySpreadFun_neg {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3))
    (idx : Fin (2 * s) → κ) (x : Fin n → ZMod 3) :
    ternarySpreadFun W idx (-x) = ternarySpreadFun W idx x := by
  classical
  rw [ternarySpreadFun_def, ternarySpreadFun_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pairwiseSpreadFun_def, neg_eq_zero, Submodule.neg_mem_iff]

/-- Nonlinearity of `ternarySpreadFun`: when $t \ge 1$ and $s \ge 1$, `ternarySpreadFun W idx`
does not coincide with any linear functional $x \mapsto v \cdot x$ on $\mathbb{F}_3^n$. -/
theorem ternarySpreadFun_not_linear {n t s : ℕ} {κ : Type*} (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    ∀ v : Fin n → ZMod 3, ternarySpreadFun W idx ≠ fun x ↦ v ⬝ᵥ x := by
  intro v hv
  let k₀ : Fin s := ⟨0, by omega⟩
  let U : Submodule (ZMod 3) (Fin n → ZMod 3) := W (idx ⟨k₀.1, by omega⟩)
  have hne_bot : U ≠ ⊥ := by
    intro hbot
    have hdim := hW.1 (idx ⟨k₀.1, by omega⟩)
    change Module.finrank (ZMod 3) U = t at hdim
    rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff U).mp hne_bot
  have hfx : ternarySpreadFun W idx x = 1 := ternarySpreadFun_of_mem_first hW hidx k₀ hxU hx0
  have hfneg : ternarySpreadFun W idx (-x) = 1 := by rw [ternarySpreadFun_neg, hfx]
  have hvx : v ⬝ᵥ x = 1 := by simpa [hfx] using (congrFun hv x).symm
  have hvneg : v ⬝ᵥ (-x) = 1 := by simpa [hfneg] using (congrFun hv (-x)).symm
  rw [dotProduct_neg, hvx] at hvneg
  exact absurd hvneg (by decide)

end PairwiseAndCombined

/-! ### 2. Hyperplane Fiber Equipartition and Euclidean Dual Disjointness -/

section FiberAndDual

/-- **Hyperplane fiber equipartition**: for an $m$-dimensional subspace $W \le \mathbb{F}_p^n$
and any vector $y \notin W^\perp$, every fiber $\{x \in W : y \cdot x = k\}$ ($k \in \mathbb{F}_p$)
has cardinality $p^{m-1}$. -/
theorem dotProduct_fiber_card {p n m : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) [DecidablePred (· ∈ W)]
    (hm : Module.finrank (ZMod p) W = m) {y : Fin n → ZMod p}
    (hy : y ∉ Submodule.euclideanDual W) (k : ZMod p) :
    (Finset.univ.filter fun x : Fin n → ZMod p ↦ x ∈ W ∧ y ⬝ᵥ x = k).card = p ^ (m - 1) := by
  rw [Submodule.card_filter_mem_dotProduct_eq W hy k, ZMod.card, hm]

/-- **Euclidean dual disjointness**: if $W_1, W_2 \le \mathbb{F}_p^n$ are disjoint subspaces
whose dimensions sum to $n$, then their Euclidean duals $W_1^\perp$ and $W_2^\perp$ are also
disjoint. -/
theorem disjoint_euclideanDual_of_complementary {p n : ℕ} [Fact p.Prime]
    {W₁ W₂ : Submodule (ZMod p) (Fin n → ZMod p)} (hdisj : Disjoint W₁ W₂)
    (hdim : Module.finrank (ZMod p) W₁ + Module.finrank (ZMod p) W₂ = n) :
    Disjoint (Submodule.euclideanDual W₁) (Submodule.euclideanDual W₂) :=
  Submodule.disjoint_euclideanDual_of_disjoint_of_finrank_add_eq hdisj
    (hdim.trans (Fintype.card_fin n).symm)

end FiberAndDual

/-! ### 3. Walsh Transform and Weight Distribution of $\mathscr{C}_f$ -/

section WalshAndWeight

private lemma card_nonzero_subspace {n : ℕ} (U : Submodule (ZMod 3) (Fin n → ZMod 3))
    [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0)).card =
      3 ^ Module.finrank (ZMod 3) U - 1 := by
  classical
  have hcardU : Fintype.card U = 3 ^ Module.finrank (ZMod 3) U := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := U), ZMod.card]
  have hbij : (Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0)).card =
      (Finset.univ.erase (0 : U)).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
      (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hx).2.2
        (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2,
        fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]

private lemma finrank_euclideanDual_eq {n : ℕ} (U : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Module.finrank (ZMod 3) (Submodule.euclideanDual U) = n - Module.finrank (ZMod 3) U := by
  have h := Submodule.finrank_add_finrank_euclideanDual U
  rw [Fintype.card_fin] at h; omega

private lemma two_mul_le_of_injective_partialSpread {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) : 2 * s ≤ 3 ^ t + 1 := by
  have h := (hW.comp_injective hidx).card_le ht ((Module.finrank_fin_fun (ZMod 3)).trans hn)
  simpa [Nat.card_zmod] using h

private lemma three_pow_mod_two (t : ℕ) : 3 ^ t % 2 = 1 := by
  induction t with | zero => rfl | succ m ih => rw [pow_succ]; omega

private lemma two_mul_le_sub_of_ne {t s : ℕ} (hle : 2 * s ≤ 3 ^ t + 1)
    (hne : s ≠ (3 ^ t + 1) / 2) : 2 * s ≤ 3 ^ t - 1 := by
  have hmod := three_pow_mod_two t; omega

private noncomputable def subTerm {n : ℕ} (U : Submodule (ZMod 3) (Fin n → ZMod 3))
    (c : ZMod 3) (ζ : ℂ) (w x : Fin n → ZMod 3) : ℂ :=
  ((U : Set (Fin n → ZMod 3)) \ {0}).indicator
    (fun y ↦ ζ ^ (c - w ⬝ᵥ y).val - ζ ^ (-w ⬝ᵥ y).val) x

private lemma subTerm_of_mem {n : ℕ} {U : Submodule (ZMod 3) (Fin n → ZMod 3)}
    {x : Fin n → ZMod 3} (hx : x ∈ U) (hx0 : x ≠ 0) (c : ZMod 3) (ζ : ℂ) (w : Fin n → ZMod 3) :
    subTerm U c ζ w x = ζ ^ (c - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val := by
  rw [subTerm, Set.indicator_of_mem]; exact ⟨hx, hx0⟩

private lemma subTerm_of_notMem {n : ℕ} {U : Submodule (ZMod 3) (Fin n → ZMod 3)}
    {x : Fin n → ZMod 3} (hx : ¬(x ∈ U ∧ x ≠ 0)) (c : ZMod 3) (ζ : ℂ) (w : Fin n → ZMod 3) :
    subTerm U c ζ w x = 0 := by
  rw [subTerm]; exact Set.indicator_of_notMem hx _

private noncomputable def dualTerm {n : ℕ} (U : Submodule (ZMod 3) (Fin n → ZMod 3))
    (a b : ℂ) (w : Fin n → ZMod 3) : ℂ :=
  (Submodule.euclideanDual U : Set (Fin n → ZMod 3)).indicator (fun _ ↦ a) w +
    (Submodule.euclideanDual U : Set (Fin n → ZMod 3))ᶜ.indicator (fun _ ↦ b) w

private lemma dualTerm_of_mem {n : ℕ} {U : Submodule (ZMod 3) (Fin n → ZMod 3)}
    {w : Fin n → ZMod 3} (hw : w ∈ Submodule.euclideanDual U) (a b : ℂ) :
    dualTerm U a b w = a := by
  rw [dualTerm, Set.indicator_of_mem hw,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero]

private lemma dualTerm_of_notMem {n : ℕ} {U : Submodule (ZMod 3) (Fin n → ZMod 3)}
    {w : Fin n → ZMod 3} (hw : w ∉ Submodule.euclideanDual U) (a b : ℂ) :
    dualTerm U a b w = b := by
  rw [dualTerm, Set.indicator_of_notMem hw, Set.indicator_of_mem (Set.mem_compl hw), zero_add]

private lemma cpow_val_ternarySpreadFun_sub {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    (ζ : ℂ) (w x : Fin n → ZMod 3) :
    ζ ^ (ternarySpreadFun W idx x - w ⬝ᵥ x).val =
      ζ ^ (-w ⬝ᵥ x).val +
        (∑ k : Fin s, subTerm (W (idx ⟨k.1, by omega⟩)) 1 ζ w x) +
        (∑ k : Fin s, subTerm (W (idx ⟨s + k.1, by omega⟩)) 2 ζ w x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [subTerm]
  · by_cases h1 : ∃ k : Fin s, x ∈ W (idx ⟨k.1, by omega⟩)
    · obtain ⟨k₀, hk₀⟩ := h1
      rw [ternarySpreadFun_of_mem_first hW hidx k₀ hk₀ hx0]
      have hs1 : (∑ k : Fin s, subTerm (W (idx ⟨k.1, by omega⟩)) 1 ζ w x) =
          ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val := by
        rw [Finset.sum_eq_single k₀]
        · exact subTerm_of_mem hk₀ hx0 1 ζ w
        · intro k _ hkk₀
          exact subTerm_of_notMem (fun h ↦ notMem_of_disjoint_idx hW hidx
            (by dsimp; exact Fin.val_ne_of_ne hkk₀) hk₀ hx0 h.1) 1 ζ w
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      have hs2 : (∑ k : Fin s, subTerm (W (idx ⟨s + k.1, by omega⟩)) 2 ζ w x) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ subTerm_of_notMem (fun h ↦
          notMem_of_disjoint_idx hW hidx (by dsimp; omega) hk₀ hx0 h.1) 2 ζ w
      rw [hs1, hs2]; ring
    · push Not at h1
      by_cases h2 : ∃ k : Fin s, x ∈ W (idx ⟨s + k.1, by omega⟩)
      · obtain ⟨k₀, hk₀⟩ := h2
        rw [ternarySpreadFun_of_mem_second hW hidx k₀ hk₀ hx0]
        have hs1 : (∑ k : Fin s, subTerm (W (idx ⟨k.1, by omega⟩)) 1 ζ w x) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ subTerm_of_notMem (fun h ↦ h1 k h.1) 1 ζ w
        have hs2 : (∑ k : Fin s, subTerm (W (idx ⟨s + k.1, by omega⟩)) 2 ζ w x) =
            ζ ^ (2 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val := by
          rw [Finset.sum_eq_single k₀]
          · exact subTerm_of_mem hk₀ hx0 2 ζ w
          · intro k _ hkk₀
            have hval : k.1 ≠ k₀.1 := Fin.val_ne_of_ne hkk₀
            exact subTerm_of_notMem (fun h ↦
              notMem_of_disjoint_idx hW hidx (by dsimp; omega) hk₀ hx0 h.1) 2 ζ w
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        rw [hs1, hs2]; ring
      · push Not at h2
        have hall : ∀ r : Fin (2 * s), x ∉ W (idx r) := fun r ↦ by
          by_cases hr : r.1 < s
          · exact h1 ⟨r.1, hr⟩
          · have heq : r = ⟨s + (r.1 - s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact h2 ⟨r.1 - s, by omega⟩
        rw [ternarySpreadFun_of_notMem hall, zero_sub, neg_dotProduct,
          Finset.sum_eq_zero (fun k _ ↦ subTerm_of_notMem (fun h ↦ h1 k h.1) 1 ζ w),
          Finset.sum_eq_zero (fun k _ ↦ subTerm_of_notMem (fun h ↦ h2 k h.1) 2 ζ w),
          add_zero, add_zero]

private lemma sum_subTerm {n t : ℕ}
    (U : Submodule (ZMod 3) (Fin n → ZMod 3)) (hdim : Module.finrank (ZMod 3) U = t)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (c : ZMod 3) (w : Fin n → ZMod 3) :
    (∑ x : Fin n → ZMod 3, subTerm U c ζ w x) =
      dualTerm U (((3 ^ t : ℂ) - 1) * (ζ ^ c.val - 1)) (1 - ζ ^ c.val) w := by
  classical
  have hind : (∑ x : Fin n → ZMod 3, subTerm U c ζ w x) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        (ζ ^ (c - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · exact subTerm_of_mem hx.1 hx.2 c ζ w
    · exact subTerm_of_notMem hx c ζ w
  rw [hind]
  by_cases hw : w ∈ Submodule.euclideanDual U
  · rw [dualTerm_of_mem hw]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        ζ ^ (c - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val = ζ ^ c.val - 1 := fun x hx ↦ by
      have hdot : w ⬝ᵥ x = 0 :=
        Submodule.mem_euclideanDual'.mp hw x (Finset.mem_filter.mp hx).2.1
      rw [neg_dotProduct, hdot, sub_zero, neg_zero, ZMod.val_zero, pow_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_nonzero_subspace U, hdim, Nat.cast_sub (Nat.one_le_pow t 3 (by omega))]
    push_cast; rfl
  · rw [dualTerm_of_notMem hw, Finset.sum_sub_distrib]
    let ψ : AddChar (ZMod 3) ℂ := AddChar.zmodChar 3 hζ.pow_eq_one
    have hψ : ψ ≠ 1 := fun h1 ↦ by
      have h1' : ψ 1 = 1 := by rw [h1]; rfl
      rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one] at h1'
      exact hζ.ne_one (by omega) h1'
    have hchar : ∀ d : ZMod 3,
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
          ζ ^ (d - w ⬝ᵥ x).val) = -ζ ^ d.val := fun d ↦ by
      have heq : (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
          ζ ^ (d - w ⬝ᵥ x).val) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
            ψ (d - w ⬝ᵥ x) :=
        Finset.sum_congr rfl fun x _ ↦ (AddChar.zmodChar_apply hζ.pow_eq_one _).symm
      rw [heq, Submodule.sum_addChar_sub_dotProduct_ne_zero_of_notMem_euclideanDual hψ U hw d]; rfl
    have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        ζ ^ (-w ⬝ᵥ x).val) = -1 := by
      have heq : (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
          ζ ^ (-w ⬝ᵥ x).val) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
            ζ ^ ((0 : ZMod 3) - w ⬝ᵥ x).val :=
        Finset.sum_congr rfl fun x _ ↦ by rw [zero_sub, neg_dotProduct]
      rw [heq, hchar 0, ZMod.val_zero, pow_zero]
    rw [hchar c, h2]; ring

private lemma ternarySpreadFun_walsh_eq_sum {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w =
      (if w = 0 then (3 ^ n : ℂ) else 0) +
        (∑ k : Fin s,
          dualTerm (W (idx ⟨k.1, by omega⟩)) (((3 ^ t : ℂ) - 1) * (ζ - 1)) (1 - ζ) w) +
        (∑ k : Fin s,
          dualTerm (W (idx ⟨s + k.1, by omega⟩)) (((3 ^ t : ℂ) - 1) * (ζ ^ 2 - 1))
            (1 - ζ ^ 2) w) := by
  classical
  rw [TauCeti.ternaryWalsh_def]
  simp_rw [cpow_val_ternarySpreadFun_sub hW hidx ζ w]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0 : (∑ x : Fin n → ZMod 3, ζ ^ (-w ⬝ᵥ x).val) = if w = 0 then (3 ^ n : ℂ) else 0 := by
    have heq : (∑ x : Fin n → ZMod 3, ζ ^ (-w ⬝ᵥ x).val) =
        ∑ x : Fin n → ZMod 3, ζ ^ ((-w) ⬝ᵥ x).val :=
      Finset.sum_congr rfl fun x _ ↦ by rw [neg_dotProduct]
    rw [heq, TauCeti.sum_pow_val_dotProduct hζ (-w)]; simp [neg_eq_zero]
  have h1 : (∑ x : Fin n → ZMod 3, ∑ k : Fin s, subTerm (W (idx ⟨k.1, by omega⟩)) 1 ζ w x) =
      ∑ k : Fin s, dualTerm (W (idx ⟨k.1, by omega⟩)) (((3 ^ t : ℂ) - 1) * (ζ - 1)) (1 - ζ) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [ZMod.val_one] using sum_subTerm (W (idx ⟨k.1, by omega⟩)) (hW.1 _) hζ 1 w
  have h2 : (∑ x : Fin n → ZMod 3, ∑ k : Fin s,
      subTerm (W (idx ⟨s + k.1, by omega⟩)) 2 ζ w x) =
      ∑ k : Fin s,
        dualTerm (W (idx ⟨s + k.1, by omega⟩)) (((3 ^ t : ℂ) - 1) * (ζ ^ 2 - 1))
          (1 - ζ ^ 2) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval2 : (2 : ZMod 3).val = 2 := rfl
    simpa [hval2] using sum_subTerm (W (idx ⟨s + k.1, by omega⟩)) (hW.1 _) hζ 2 w
  rw [h0, h1, h2]

private lemma sum_fin_dualTerm_of_mem {n s : ℕ}
    (U : Fin s → Submodule (ZMod 3) (Fin n → ZMod 3)) (w : Fin n → ZMod 3)
    (hU : ∀ k : Fin s, w ∈ Submodule.euclideanDual (U k)) (a b : ℂ) :
    (∑ k : Fin s, dualTerm (U k) a b w) = (s : ℂ) * a := by
  rw [Finset.sum_congr rfl fun k _ ↦ dualTerm_of_mem (hU k) a b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_fin_dualTerm_of_notMem {n s : ℕ}
    (U : Fin s → Submodule (ZMod 3) (Fin n → ZMod 3)) (w : Fin n → ZMod 3)
    (hU : ∀ k : Fin s, w ∉ Submodule.euclideanDual (U k)) (a b : ℂ) :
    (∑ k : Fin s, dualTerm (U k) a b w) = (s : ℂ) * b := by
  rw [Finset.sum_congr rfl fun k _ ↦ dualTerm_of_notMem (hU k) a b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_fin_dualTerm_single {n s : ℕ} (hs : 1 ≤ s) (k₀ : Fin s)
    (U : Fin s → Submodule (ZMod 3) (Fin n → ZMod 3)) (w : Fin n → ZMod 3)
    (hU : ∀ k : Fin s, w ∈ Submodule.euclideanDual (U k) ↔ k = k₀) (a b : ℂ) :
    (∑ k : Fin s, dualTerm (U k) a b w) = a + ((s : ℂ) - 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), dualTerm_of_mem ((hU k₀).mpr rfl)]
  have htail : (∑ k ∈ Finset.univ.erase k₀, dualTerm (U k) a b w) = ((s : ℂ) - 1) * b := by
    have hc : ∀ k ∈ Finset.univ.erase k₀, dualTerm (U k) a b w = b := fun k hk ↦
      dualTerm_of_notMem (mt (hU k).mp (Finset.mem_erase.mp hk).1) a b
    rw [Finset.sum_congr rfl hc, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hs]
    push_cast; rfl
  rw [htail]

private lemma ternarySpreadFun_walsh_neg {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3))
    (idx : Fin (2 * s) → κ) (ζ : ℂ) (w : Fin n → ZMod 3) :
    TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) (-w) =
      TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w := by
  rw [TauCeti.ternaryWalsh_def, TauCeti.ternaryWalsh_def,
    ← Fintype.sum_equiv (Equiv.neg (Fin n → ZMod 3)) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.neg_apply, ternarySpreadFun_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private lemma complex_three_pow_re_im (m : ℕ) :
    ((3 : ℂ) ^ m).re = (3 ^ m : ℝ) ∧ ((3 : ℂ) ^ m).im = 0 := by
  have h : (3 : ℂ) ^ m = ((3 ^ m : ℕ) : ℂ) := by exact_mod_cast (rfl : 3 ^ m = 3 ^ m)
  rw [h]; exact ⟨(Complex.natCast_re (3 ^ m)).trans (Nat.cast_pow 3 m), Complex.natCast_im _⟩

/-- **Ternary Walsh transform real-part evaluation**: for a partial $t$-spread family $W$ in
$\mathbb{F}_3^n$ ($n = 2t$) and an injective selection `idx : Fin (2 * s) → κ` ($s \ge 1$),
$\mathrm{Re}(\hat{f}(w))$ takes the three explicit values corresponding to $w = 0$,
$w \notin \bigcup_{r} W_{i_r}^\perp$, and $w \in W_{i_r}^\perp \setminus \{0\}$. -/
theorem ternarySpreadFun_walsh_re {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (w = 0 →
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re =
        (3 ^ n : ℝ) - 3 * (s : ℝ) * ((3 ^ t : ℝ) - 1)) ∧
    ((∀ r : Fin (2 * s), w ∉ Submodule.euclideanDual (W (idx r))) →
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re = 3 * (s : ℝ)) ∧
    ((∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r)) ∧ w ≠ 0) →
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re =
        -((3 ^ (t + 1) : ℝ) / 2) + 3 * (s : ℝ)) := by
  classical
  have hcyc : 1 + ζ + ζ ^ 2 = 0 := TauCeti.one_add_add_sq_eq_zero hζ
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [ternarySpreadFun_walsh_eq_sum hW hidx hζ 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      sum_fin_dualTerm_of_mem _ 0 (fun _ ↦ Submodule.zero_mem _),
      sum_fin_dualTerm_of_mem _ 0 (fun _ ↦ Submodule.zero_mem _)]
    have hcx : (3 ^ n : ℂ) + (s : ℂ) * (((3 ^ t : ℂ) - 1) * (ζ - 1)) +
        (s : ℂ) * (((3 ^ t : ℂ) - 1) * (ζ ^ 2 - 1)) =
        (3 ^ n : ℂ) - 3 * (s : ℂ) * ((3 ^ t : ℂ) - 1) := by
      linear_combination (s : ℂ) * ((3 ^ t : ℂ) - 1) * hcyc
    rw [hcx]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, sub_zero, mul_zero, add_zero,
      zero_mul, (complex_three_pow_re_im n).1, (complex_three_pow_re_im t).1]
  · intro hall
    have hw0 : w ≠ 0 := fun h0 ↦ hall ⟨0, by omega⟩ (h0 ▸ Submodule.zero_mem _)
    rw [ternarySpreadFun_walsh_eq_sum hW hidx hζ w, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
      zero_add, sum_fin_dualTerm_of_notMem _ w (fun k ↦ hall _),
      sum_fin_dualTerm_of_notMem _ w (fun k ↦ hall _)]
    have hcx : (s : ℂ) * (1 - ζ) + (s : ℂ) * (1 - ζ ^ 2) = 3 * (s : ℂ) := by
      linear_combination -(s : ℂ) * hcyc
    rw [hcx]; simp
  · rintro ⟨r₀, hr₀_mem, hw0⟩
    have hnot_other : ∀ r : Fin (2 * s), r ≠ r₀ →
        w ∉ Submodule.euclideanDual (W (idx r)) := fun r hne hmem ↦ by
      have hdim : Module.finrank (ZMod 3) (W (idx r)) +
          Module.finrank (ZMod 3) (W (idx r₀)) = n := by
        rw [hW.1 (idx r), hW.1 (idx r₀), hn, two_mul]
      exact hw0 (Submodule.disjoint_def.mp
        (disjoint_euclideanDual_of_complementary (hW.2.1 (hidx.ne hne)) hdim) w hmem hr₀_mem)
    rw [ternarySpreadFun_walsh_eq_sum hW hidx hζ w, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
      zero_add]
    by_cases hr₀_lt : r₀.1 < s
    · rw [sum_fin_dualTerm_single hs ⟨r₀.1, hr₀_lt⟩ (fun k ↦ W (idx ⟨k.1, by omega⟩)) w
          (fun k ↦ ⟨fun hm ↦ by
              by_contra hne
              exact hnot_other ⟨k.1, by omega⟩
                (Fin.mk.inj_iff.ne.mpr (Fin.val_ne_of_ne hne)) hm,
            fun h ↦ by subst h; exact hr₀_mem⟩),
        sum_fin_dualTerm_of_notMem _ w (fun k ↦ hnot_other ⟨s + k.1, by omega⟩
          (Fin.mk.inj_iff.ne.mpr (by omega)))]
      have hcx : ((3 ^ t : ℂ) - 1) * (ζ - 1) + ((s : ℂ) - 1) * (1 - ζ) +
          (s : ℂ) * (1 - ζ ^ 2) = (3 ^ t : ℂ) * (ζ - 1) + 3 * (s : ℂ) := by
        linear_combination -(s : ℂ) * hcyc
      rw [hcx]
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat,
        Complex.natCast_im, Complex.im_ofNat, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, zero_mul, (complex_three_pow_re_im t).1,
        (complex_three_pow_re_im t).2, TauCeti.re_eq_neg_half hζ]
      rw [pow_succ]; ring
    · let k₀ : Fin s := ⟨r₀.1 - s, by omega⟩
      rw [sum_fin_dualTerm_of_notMem _ w (fun k ↦ hnot_other ⟨k.1, by omega⟩
          (Fin.mk.inj_iff.ne.mpr (by omega))),
        sum_fin_dualTerm_single hs k₀ (fun k ↦ W (idx ⟨s + k.1, by omega⟩)) w
          (fun k ↦ ⟨fun hm ↦ by
              by_contra hne
              have hval : k.1 ≠ k₀.1 := Fin.val_ne_of_ne hne
              dsimp [k₀] at hval
              exact hnot_other ⟨s + k.1, by omega⟩ (Fin.mk.inj_iff.ne.mpr (by omega)) hm,
            fun h ↦ by
              have heq : (⟨s + k.1, by omega⟩ : Fin (2 * s)) = r₀ := by
                subst h; exact Fin.ext (by dsimp [k₀]; omega)
              rw [heq]; exact hr₀_mem⟩)]
      have hcx : (s : ℂ) * (1 - ζ) +
          (((3 ^ t : ℂ) - 1) * (ζ ^ 2 - 1) + ((s : ℂ) - 1) * (1 - ζ ^ 2)) =
          (3 ^ t : ℂ) * (ζ ^ 2 - 1) + 3 * (s : ℂ) := by
        linear_combination -(s : ℂ) * hcyc
      rw [hcx]
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat,
        Complex.natCast_im, Complex.im_ofNat, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, zero_mul, (complex_three_pow_re_im t).1,
        (complex_three_pow_re_im t).2, TauCeti.re_sq_eq_neg_half hζ]
      rw [pow_succ]; ring

/-- Length of the ternary linear code $\mathscr{C}_f$: there are $3^n - 1$ nonzero evaluation
points in $\mathbb{F}_3^n$. -/
theorem ternarySpreadCode_length (n : ℕ) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 := by
  rw [TauCeti.card_nonzeroFinVec, ZMod.card]

/-- Dimension of the ternary linear code $\mathscr{C}_f$:
$\dim_{\mathbb{F}_3}(\mathscr{C}_f) = n + 1$ whenever $t \ge 1$ and $s \ge 1$. -/
theorem ternarySpreadCode_finrank {n t s : ℕ} {κ : Type*} (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Module.finrank (ZMod 3)
      (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) = n + 1 :=
  TauCeti.finrank_genericEvalCode_of_not_linear ternarySpreadFun_zero
    (ternarySpreadFun_not_linear ht hs hW hidx)

private lemma two_mul_le_three_pow_sub_pred {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) : 2 * s ≤ 3 ^ n - 3 ^ (n - 1) := by
  have hle := two_mul_le_of_injective_partialSpread hn ht hW hidx
  subst hn
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  cases m with
  | zero => norm_num at hle ⊢; omega
  | succ k =>
    have hpow : 3 ^ (k + 1 + 1) ≤ 3 ^ (2 * (k + 1 + 1) - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : 3 ^ (2 * (k + 1 + 1)) = 3 * 3 ^ (2 * (k + 1 + 1) - 1) := by
      have heq : 2 * (k + 1 + 1) = (2 * (k + 1 + 1) - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
    omega

private lemma genericEvalWeight_ternarySpreadFun_eq {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    [∀ i, DecidablePred (· ∈ Submodule.euclideanDual (W i))]
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re / 3) =
      if w = 0 then ((2 * s * (3 ^ t - 1) : ℕ) : ℝ)
      else if ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r)) then
        ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s : ℕ) : ℝ)
      else ((3 ^ n - 3 ^ (n - 1) - 2 * s : ℕ) : ℝ) := by
  have hwalsh := ternarySpreadFun_walsh_re hn hs hW hidx hζ w
  have h1t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
  have hsub_le : 2 * s ≤ 3 ^ n - 3 ^ (n - 1) :=
    two_mul_le_three_pow_sub_pred hn ht hW hidx
  have hpow_le : 3 ^ (n - 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_eq : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
  have hpow_t1 : (3 ^ (t + 1) : ℝ) = 3 * (3 ^ t : ℝ) := by rw [pow_succ']
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hwalsh.1 rfl,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1t]; push_cast; linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0)]
    by_cases hdual : ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r))
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdual h)]
      obtain ⟨r, hr⟩ := hdual
      rw [hwalsh.2.2 ⟨r, hr, hw0⟩, Nat.cast_sub (hsub_le.trans (Nat.le_add_right _ _)),
        Nat.cast_add, Nat.cast_sub hpow_le]; push_cast; linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdual)]
      push Not at hdual
      rw [hwalsh.2.1 hdual, Nat.cast_sub hsub_le, Nat.cast_sub hpow_le]; push_cast; linarith

private lemma sum_ite_eq_const {α : Type*} (S : Finset α) (f : α → ℕ) (v k : ℕ)
    (hf : ∀ x ∈ S, f x = v) :
    (∑ x ∈ S, if f x = k then 1 else 0) = if k = v then S.card else 0 := by
  have hc : ∀ x ∈ S, (if f x = k then 1 else 0) = if k = v then 1 else 0 := fun x hx ↦ by
    rw [hf x hx]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; split_ifs <;> simp

/-- **Weight distribution of $\mathscr{C}_f$**: for all $k \in \mathbb{N}$ (including parameters
such as $s = 3^{t-1}$ where two weights coincide), the weight distribution of
`TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)` equals the five-term indicator sum
with repaired multiplicities $1, 2, 3^n - 1, 2(3^t + 1 - 2s)(3^t - 1), 4s(3^t - 1)$. -/
theorem ternarySpreadCode_weightDistribution {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) (k : ℕ) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k =
      (if k = 0 then 1 else 0) +
      (if k = 2 * s * (3 ^ t - 1) then 2 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) - 2 * s then 2 * (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s then 4 * s * (3 ^ t - 1) else 0) := by
  classical
  let ζ := ZMod.stdAddChar (N := 3) 1
  have hζ : IsPrimitiveRoot ζ 3 := TauCeti.isPrimitiveRoot_stdAddChar_one_three
  rw [TauCeti.weightDistribution_genericEvalCode_eq_add ternarySpreadFun_zero
    (ternarySpreadFun_not_linear ht hs hW hidx) hζ k]
  let wt : (Fin n → ZMod 3) → ℕ := fun w ↦
    if w = 0 then 2 * s * (3 ^ t - 1)
    else if ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r)) then
      3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s
    else 3 ^ n - 3 ^ (n - 1) - 2 * s
  have hfilt_eq :
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re / 3) =
          (k : ℝ)) =
      (Finset.univ : Finset (Fin n → ZMod 3)).filter (fun w ↦ wt w = k) := by
    refine Finset.filter_congr fun w _ ↦ ?_
    rw [genericEvalWeight_ternarySpreadFun_eq hn ht hs hW hidx hζ w]
    dsimp [wt]; split_ifs <;> exact Nat.cast_inj (R := ℝ)
  rw [hfilt_eq]
  let S_dual : Finset (Fin n → ZMod 3) := Finset.univ.filter fun w ↦
    w ≠ 0 ∧ ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r))
  let S_out : Finset (Fin n → ZMod 3) := Finset.univ.filter fun w ↦
    w ≠ 0 ∧ ¬ ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r))
  have huniv : (Finset.univ : Finset (Fin n → ZMod 3)) = insert 0 (S_dual ∪ S_out) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_dual, S_out,
      Finset.mem_filter, true_and, true_iff]
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · by_cases hd : ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r))
      · exact Or.inr (Or.inl ⟨hw0, hd⟩)
      · exact Or.inr (Or.inr ⟨hw0, hd⟩)
  have h0_not : (0 : Fin n → ZMod 3) ∉ S_dual ∪ S_out := by simp [S_dual, S_out]
  have hdisj_do : Disjoint S_dual S_out := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    exact (Finset.mem_filter.mp hw2).2.2 (Finset.mem_filter.mp hw1).2.2
  have hcard_dual : S_dual.card = 2 * s * (3 ^ t - 1) := by
    let piece : Fin (2 * s) → Finset (Fin n → ZMod 3) := fun r ↦
      Finset.univ.filter fun w ↦ w ∈ Submodule.euclideanDual (W (idx r)) ∧ w ≠ 0
    have hbi : S_dual = Finset.univ.biUnion piece := by
      ext w
      simp only [S_dual, piece, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      tauto
    have hdisj : ((Finset.univ : Finset (Fin (2 * s))) : Set (Fin (2 * s))).PairwiseDisjoint
        piece := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp hw1).2; have h2 := (Finset.mem_filter.mp hw2).2
      have hdim : Module.finrank (ZMod 3) (W (idx r₁)) +
          Module.finrank (ZMod 3) (W (idx r₂)) = n := by
        rw [hW.1 (idx r₁), hW.1 (idx r₂), hn, two_mul]
      exact h1.2 (Submodule.disjoint_def.mp
        (disjoint_euclideanDual_of_complementary (hW.2.1 (hidx.ne hne)) hdim) w h1.1 h2.1)
    have hconst : ∀ r ∈ (Finset.univ : Finset (Fin (2 * s))),
        (piece r).card = 3 ^ t - 1 := fun r _ ↦ by
      rw [card_nonzero_subspace, finrank_euclideanDual_eq, hW.1 (idx r), hn,
        show 2 * t - t = t by omega]
    rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard_out : S_out.card = (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) := by
    have htot : (Finset.univ : Finset (Fin n → ZMod 3)).card = 3 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [huniv, Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj_do,
      hcard_dual] at htot
    have h2s : 2 * s ≤ 3 ^ t + 1 := two_mul_le_of_injective_partialSpread hn ht hW hidx
    have h1t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
    have hprod : (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) + 2 * s * (3 ^ t - 1) + 1 = 3 ^ n := by
      have hid : (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) + 2 * s * (3 ^ t - 1) =
          (3 ^ t + 1) * (3 ^ t - 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel h2s]
      rw [hid, Nat.add_mul, one_mul, Nat.mul_sub, mul_one]
      have hsq : 3 ^ t * 3 ^ t = 3 ^ n := by rw [← pow_add, ← two_mul, ← hn]
      have hle_sq : 3 ^ t ≤ 3 ^ t * 3 ^ t := Nat.le_mul_self (3 ^ t)
      omega
    omega
  rw [Finset.card_filter, huniv, Finset.sum_insert h0_not, Finset.sum_union hdisj_do]
  have ht0 : (if wt 0 = k then 1 else 0) = if k = 2 * s * (3 ^ t - 1) then 1 else 0 := by
    have heq : wt 0 = 2 * s * (3 ^ t - 1) := by
      dsimp [wt]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [heq]; split_ifs <;> omega
  have htd := sum_ite_eq_const S_dual wt (3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s) k fun w hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hd⟩
    dsimp [wt]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0), ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
  have hto := sum_ite_eq_const S_out wt (3 ^ n - 3 ^ (n - 1) - 2 * s) k fun w hw ↦ by
    rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hd⟩
    dsimp [wt]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0), ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
  rw [ht0, htd, hto, hcard_dual, hcard_out]
  have hm1 : 4 * s * (3 ^ t - 1) = 2 * (2 * s * (3 ^ t - 1)) := by ring
  have hm2 : 2 * (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) =
      2 * ((3 ^ t + 1 - 2 * s) * (3 ^ t - 1)) := by ring
  rw [hm1, hm2]; split_ifs <;> omega

private lemma three_pow_bounds_of_le {n t s : ℕ} (hn : n = 2 * t) (hn6 : 6 ≤ n)
    (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2)) :
    2 * s * 3 ^ t < 3 ^ n - 3 ^ (n - 1) ∧ 3 * (2 * s * 3 ^ t) ≤ 3 ^ n - 3 ^ (n - 1) ∧
    2 * s < 3 ^ t ∧ 27 ≤ 3 ^ t := by
  subst hn
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  have hm3 : m + 3 - 2 = m + 1 := by omega
  rw [hm3] at hs_le
  have hpow_t : 3 ^ (m + 3) = 9 * 3 ^ (m + 1) := by
    rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; ring
  have hpow_pred : 3 ^ (2 * (m + 3) - 1) = 27 * 3 ^ (m + 1) * 3 ^ (m + 1) := by
    have heq : 2 * (m + 3) - 1 = (m + 1) + (m + 1) + 3 := by omega
    rw [heq, pow_add, pow_add]; ring
  have hpow_n : 3 ^ (2 * (m + 3)) = 3 * 3 ^ (2 * (m + 3) - 1) := by
    have heq : 2 * (m + 3) = (2 * (m + 3) - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
  have hsub : 3 ^ (2 * (m + 3)) - 3 ^ (2 * (m + 3) - 1) =
      2 * (27 * 3 ^ (m + 1) * 3 ^ (m + 1)) := by rw [← hpow_pred]; omega
  have h1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by omega)
  have hsq : 3 ^ (m + 1) ≤ 3 ^ (m + 1) * 3 ^ (m + 1) := Nat.le_mul_self (3 ^ (m + 1))
  rw [hsub, hpow_t]; refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩

/-- Strict ordering of the five nonzero-multiplicity weights of $\mathscr{C}_f$ when $n = 2t \ge 6$
and $1 \le s \le 3^{t-2}$:
$0 < 2s(3^t - 1) < 3^n - 3^{n-1} - 2s < 3^n - 3^{n-1} < 3^n - 3^{n-1} + 3^t - 2s$. -/
theorem ternarySpreadCode_weights_lt {n t s : ℕ} (hn : n = 2 * t) (hn6 : 6 ≤ n)
    (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2)) :
    0 < 2 * s * (3 ^ t - 1) ∧ 2 * s * (3 ^ t - 1) < 3 ^ n - 3 ^ (n - 1) - 2 * s ∧
    3 ^ n - 3 ^ (n - 1) - 2 * s < 3 ^ n - 3 ^ (n - 1) ∧
    3 ^ n - 3 ^ (n - 1) < 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s := by
  obtain ⟨hlt1, _, h2s_lt, h27⟩ := three_pow_bounds_of_le hn hn6 hs hs_le
  have hmul : 2 * s * (3 ^ t - 1) + 2 * s = 2 * s * 3 ^ t := by
    rw [Nat.mul_sub, mul_one]
    have hle : 2 * s ≤ 2 * s * 3 ^ t := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsub_pos : 0 < 3 ^ t - 1 := by omega
  exact ⟨by positivity, by omega, by omega, by omega⟩

/-- Multiplicity $A_0 = 1$ of the zero codeword in $\mathscr{C}_f$. -/
theorem ternarySpreadCode_weightDistribution_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) 0 = 1 := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  rw [ternarySpreadCode_weightDistribution hn (by omega) hs hW hidx 0]; split_ifs <;> omega

/-- Multiplicity $A_{2s(3^t - 1)} = 2$ in $\mathscr{C}_f$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem ternarySpreadCode_weightDistribution_two_mul_s {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (2 * s * (3 ^ t - 1)) = 2 := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  rw [ternarySpreadCode_weightDistribution hn (by omega) hs hW hidx]; split_ifs <;> omega

/-- Multiplicity $A_{3^n - 3^{n-1} - 2s} = 2(3^t + 1 - 2s)(3^t - 1)$ in $\mathscr{C}_f$ when
$n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$. -/
theorem ternarySpreadCode_weightDistribution_three_pow_sub_sub {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (3 ^ n - 3 ^ (n - 1) - 2 * s) =
      2 * (3 ^ t + 1 - 2 * s) * (3 ^ t - 1) := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  rw [ternarySpreadCode_weightDistribution hn (by omega) hs hW hidx]; split_ifs <;> omega

/-- Multiplicity $A_{3^n - 3^{n-1}} = 3^n - 1$ in $\mathscr{C}_f$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem ternarySpreadCode_weightDistribution_three_pow_sub {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (3 ^ n - 3 ^ (n - 1)) = 3 ^ n - 1 := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  rw [ternarySpreadCode_weightDistribution hn (by omega) hs hW hidx]; split_ifs <;> omega

/-- Multiplicity $A_{3^n - 3^{n-1} + 3^t - 2s} = 4s(3^t - 1)$ in $\mathscr{C}_f$ when
$n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$. -/
theorem ternarySpreadCode_weightDistribution_three_pow_sub_add {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s) =
      4 * s * (3 ^ t - 1) := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  rw [ternarySpreadCode_weightDistribution hn (by omega) hs hW hidx]; split_ifs <;> omega

/-- Vanishing of $A_k(\mathscr{C}_f)$ outside the five weight values. -/
theorem ternarySpreadCode_weightDistribution_of_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) {k : ℕ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 2 * s * (3 ^ t - 1))
    (hk2 : k ≠ 3 ^ n - 3 ^ (n - 1)) (hk3 : k ≠ 3 ^ n - 3 ^ (n - 1) - 2 * s)
    (hk4 : k ≠ 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s) :
    Set.weightDistribution (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k = 0 := by
  rw [ternarySpreadCode_weightDistribution hn ht hs hW hidx k]
  simp [hk0, hk1, hk2, hk3, hk4]

end WalshAndWeight

/-! ### 4. Minimality and Violation of the Ashikhmin–Barg Condition -/

section MinimalityAndAshikhminBarg

private lemma walsh_re_cases {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (w = 0 ∧ (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re =
      (3 ^ n : ℝ) - 3 * (s : ℝ) * ((3 ^ t : ℝ) - 1)) ∨
    (w ≠ 0 ∧ (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re = 3 * (s : ℝ)) ∨
    (w ≠ 0 ∧ (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re =
      -((3 ^ (t + 1) : ℝ) / 2) + 3 * (s : ℝ)) := by
  have h := ternarySpreadFun_walsh_re hn hs hW hidx hζ w
  by_cases hw0 : w = 0
  · exact Or.inl ⟨hw0, h.1 hw0⟩
  · by_cases hd : ∃ r : Fin (2 * s), w ∈ Submodule.euclideanDual (W (idx r))
    · obtain ⟨r, hr⟩ := hd; exact Or.inr (Or.inr ⟨hw0, h.2.2 ⟨r, hr, hw0⟩⟩)
    · push Not at hd; exact Or.inr (Or.inl ⟨hw0, h.2.1 hd⟩)

private lemma walsh_real_params {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne : s ≠ (3 ^ t + 1) / 2)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    (1 : ℝ) ≤ (s : ℝ) ∧ 2 * (s : ℝ) ≤ (3 ^ t : ℝ) - 1 ∧
      (27 : ℝ) ≤ (3 ^ t : ℝ) ∧ (3 ^ n : ℝ) = (3 ^ t : ℝ) * (3 ^ t : ℝ) ∧
      (3 ^ (t + 1) : ℝ) = 3 * (3 ^ t : ℝ) := by
  have ht : 1 ≤ t := by omega
  have ht3 : 3 ≤ t := by omega
  have h2s_le : 2 * s ≤ 3 ^ t - 1 :=
    two_mul_le_sub_of_ne (two_mul_le_of_injective_partialSpread hn ht hW hidx) hs_ne
  have h1t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
  refine ⟨Nat.one_le_cast.mpr hs, ?_, ?_, ?_, ?_⟩
  · have hcast : ((2 * s : ℕ) : ℝ) ≤ ((3 ^ t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h2s_le
    rw [Nat.cast_sub h1t] at hcast; push_cast at hcast; exact hcast
  · exact_mod_cast (show 3 ^ 3 ≤ 3 ^ t from Nat.pow_le_pow_right (by omega) ht3)
  · rw [hn, two_mul, pow_add]
  · rw [pow_succ']

private lemma walsh_re_le_of_ne_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    -((3 ^ (t + 1) : ℝ) / 2) + 3 * (s : ℝ) ≤
        (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re ∧
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re ≤ 3 * (s : ℝ) := by
  have hpos : (0 : ℝ) < (3 ^ (t + 1) : ℝ) / 2 := by positivity
  rcases walsh_re_cases hn hs hW hidx hζ w with ⟨h0, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact absurd h0 hw
  · rw [h]; exact ⟨by linarith, le_rfl⟩
  · rw [h]; exact ⟨le_rfl, by linarith⟩

private lemma walsh_re_sum_of_zero {n s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)} {idx : Fin (2 * s) → κ}
    (ζ : ℂ) {u v w : Fin n → ZMod 3} (hu : u = 0) (hsum : u + v + w = 0) :
    (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) u).re +
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) v).re +
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w).re =
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) 0).re +
        2 * (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) v).re := by
  subst hu; rw [zero_add] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum, ternarySpreadFun_walsh_neg]; ring

/-- **First ternary Walsh-sum condition**: for $n = 2t \ge 6$, $1 \le s$, and
$s \neq (3^t + 1)/2$, any pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with
$w_1 + w_2 + w_3 = 0$ satisfy
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) + \mathrm{Re}(\hat{f}(w_3)) \neq 3^n$. -/
theorem ternarySpreadFun_walsh_sum_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne : s ≠ (3 ^ t + 1) / 2)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {w₁ w₂ w₃ : Fin n → ZMod 3} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsum : w₁ + w₂ + w₃ = 0) :
    (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re +
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re +
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re ≠ (3 ^ n : ℝ) := by
  obtain ⟨hsR, h2sR, h3t27, h3n, h3t1⟩ := walsh_real_params hn hn6 hs hs_ne hW hidx
  have hzero_case : ∀ v : Fin n → ZMod 3, v ≠ 0 →
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) 0).re +
        2 * (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) v).re ≠ (3 ^ n : ℝ) := by
    intro v hv
    have h0 := (ternarySpreadFun_walsh_re hn hs hW hidx hζ 0).1 rfl
    have hv_le := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hv).2
    rw [h0]; nlinarith
  by_cases hw1 : w₁ = 0
  · rw [walsh_re_sum_of_zero ζ hw1 hsum]; exact hzero_case w₂ (hw1 ▸ h12).symm
  · by_cases hw2 : w₂ = 0
    · have hsum' : w₂ + w₁ + w₃ = 0 := by rw [add_comm w₂ w₁]; exact hsum
      rw [add_comm (TauCeti.ternaryWalsh _ _ w₁).re, walsh_re_sum_of_zero ζ hw2 hsum']
      exact hzero_case w₁ (fun h10 ↦ h13 (by simpa [h10, hw2] using hsum.symm))
    · by_cases hw3 : w₃ = 0
      · have hsum' : w₃ + w₂ + w₁ = 0 := by
          rw [add_comm (w₁ + w₂) w₃, add_comm w₁ w₂, ← add_assoc] at hsum; exact hsum
        have heq : (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re +
            (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re +
            (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re =
            (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re +
              (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re +
              (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re := by ring
        rw [heq, walsh_re_sum_of_zero ζ hw3 hsum']; exact hzero_case w₂ (hw3 ▸ h23)
      · have hb1 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw1).2
        have hb2 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw2).2
        have hb3 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw3).2
        nlinarith

/-- **Second ternary Walsh-sum condition**: for $n = 2t \ge 6$, $1 \le s$, and
$s \neq (3^t + 1)/2$, any pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with
$w_1 + w_2 + w_3 = 0$ satisfy
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) - 2\,\mathrm{Re}(\hat{f}(w_3)) \neq 3^n$. -/
theorem ternarySpreadFun_walsh_diff_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne : s ≠ (3 ^ t + 1) / 2)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {w₁ w₂ w₃ : Fin n → ZMod 3} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsum : w₁ + w₂ + w₃ = 0) :
    (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re +
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re -
      2 * (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re ≠ (3 ^ n : ℝ) := by
  obtain ⟨hsR, h2sR, h3t27, h3n, h3t1⟩ := walsh_real_params hn hn6 hs hs_ne hW hidx
  have hzero_left : ∀ v : Fin n → ZMod 3, v ≠ 0 →
      (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) 0).re -
        (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) v).re ≠ (3 ^ n : ℝ) := by
    intro v hv
    have h0 := (ternarySpreadFun_walsh_re hn hs hW hidx hζ 0).1 rfl
    rcases walsh_re_cases hn hs hW hidx hζ v with ⟨h, _⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩
    · exact absurd h hv
    · rw [h0, hv']; nlinarith
    · rw [h0, hv']; nlinarith
  by_cases hw1 : w₁ = 0
  · subst hw1; rw [zero_add] at hsum
    have heq : (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re =
        (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re := by
      rw [eq_neg_of_add_eq_zero_right hsum, ternarySpreadFun_walsh_neg]
    rw [heq, show ∀ a b : ℝ, a + b - 2 * b = a - b from fun _ _ ↦ by ring]
    exact hzero_left w₂ (Ne.symm h12)
  · by_cases hw2 : w₂ = 0
    · subst hw2; rw [add_zero] at hsum
      have heq : (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₃).re =
          (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re := by
        rw [eq_neg_of_add_eq_zero_right hsum, ternarySpreadFun_walsh_neg]
      rw [heq, show ∀ a b : ℝ, a + b - 2 * a = b - a from fun _ _ ↦ by ring]
      exact hzero_left w₁ (fun h10 ↦ h13 (by simpa [h10] using hsum.symm))
    · by_cases hw3 : w₃ = 0
      · subst hw3; rw [add_zero] at hsum
        have heq : (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₁).re =
            (TauCeti.ternaryWalsh ζ (ternarySpreadFun W idx) w₂).re := by
          rw [eq_neg_of_add_eq_zero_left hsum, ternarySpreadFun_walsh_neg]
        have h0 := (ternarySpreadFun_walsh_re hn hs hW hidx hζ 0).1 rfl
        rw [heq, h0]
        rcases walsh_re_cases hn hs hW hidx hζ w₂ with ⟨h, _⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩
        · exact absurd h h23
        · rw [hv']; nlinarith
        · rw [hv']; nlinarith
      · have hb1 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw1).2
        have hb2 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw2).2
        have hb3 := (walsh_re_le_of_ne_zero hn hs hW hidx hζ hw3).1
        nlinarith

/-- **$1$-Minimality of $\mathscr{C}_f$**: for $n = 2t \ge 6$, $1 \le s$, and
$s \neq (3^t + 1)/2$, `TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)` is a
$1$-minimal $[3^n - 1, n + 1]$ linear code over $\mathbb{F}_3$. -/
theorem ternarySpreadCode_isMinimalCode {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne : s ≠ (3 ^ t + 1) / 2)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 ∧
      Module.finrank (ZMod 3)
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) = n + 1 ∧
      (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)).IsMinimalCode 1 := by
  have ht : 1 ≤ t := by omega
  refine ⟨ternarySpreadCode_length n, ternarySpreadCode_finrank ht hs hW hidx, ?_⟩
  rw [TauCeti.isMinimalCode_one_genericEvalCode_iff ternarySpreadFun_zero
    (ternarySpreadFun_not_linear ht hs hW hidx) TauCeti.isPrimitiveRoot_stdAddChar_one_three]
  intro w₁ w₂ w₃ h12 h13 h23 hsum
  exact ⟨ternarySpreadFun_walsh_sum_ne hn hn6 hs hs_ne hW hidx
      TauCeti.isPrimitiveRoot_stdAddChar_one_three h12 h13 h23 hsum,
    ternarySpreadFun_walsh_diff_ne hn hn6 hs hs_ne hW hidx
      TauCeti.isPrimitiveRoot_stdAddChar_one_three h12 h13 h23 hsum⟩

private lemma genericEvalCode_weight_mem {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx)
    {c : {x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3}
    (hc : c ∈ TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) (hc0 : c ≠ 0) :
    hammingNorm c = 2 * s * (3 ^ t - 1) ∨ hammingNorm c = 3 ^ n - 3 ^ (n - 1) ∨
      hammingNorm c = 3 ^ n - 3 ^ (n - 1) - 2 * s ∨
      hammingNorm c = 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s := by
  have hne : Set.weightDistribution
      (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
        Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (hammingNorm c) ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨c, hc, rfl⟩
  have hpos : hammingNorm c ≠ 0 := Nat.ne_of_gt (hammingNorm_pos_iff.mpr hc0)
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  exact hne (ternarySpreadCode_weightDistribution_of_ne hn ht hs hW hidx hpos h1 h2 h3 h4)

/-- **Minimum Hamming distance of $\mathscr{C}_f$**: when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$, $w_{\min}(\mathscr{C}_f) = 2s(3^t - 1)$. -/
theorem ternarySpreadCode_minDist_eq {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    Set.hammingMinDist (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
      Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) = 2 * s * (3 ^ t - 1) := by
  have ht : 1 ≤ t := by omega
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  have hne_bot :
      (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hC0 : TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) = ⊥ :=
      Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp hbot x
    have hdim := ternarySpreadCode_finrank ht hs hW hidx
    rw [hC0, finrank_bot] at hdim; omega
  apply le_antisymm
  · have hwd := ternarySpreadCode_weightDistribution_two_mul_s hn hn6 hs hs_le hW hidx
    obtain ⟨c, hc, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp
      (hwd ▸ (by decide : 2 ≠ 0))
    exact (Set.hammingMinDist_le_hammingNorm
      (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)).zero_mem hc
      (hammingNorm_pos_iff.mp (hwt ▸ hlt.1))).trans_eq hwt
  · change 2 * s * (3 ^ t - 1) ≤ Set.hammingMinDist
      ((TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)).toAddSubgroup :
        Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro c hc hc0
    rcases genericEvalCode_weight_mem hn ht hs hW hidx hc hc0 with h | h | h | h <;> omega

/-- **Maximum nonzero Hamming weight of $\mathscr{C}_f$**: when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$, $w_{\max}(\mathscr{C}_f) = 3^n - 3^{n-1} + 3^t - 2s$. -/
theorem ternarySpreadCode_maxNonzeroWeight_eq {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    TauCeti.maxNonzeroWeight (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) =
      3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s := by
  have ht : 1 ≤ t := by omega
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  apply le_antisymm
  · rw [PaperLib.InformationTheory.Cryptography.maxNonzeroWeight_le_iff]
    intro c hc hc0
    rcases genericEvalCode_weight_mem hn ht hs hW hidx hc hc0 with h | h | h | h <;> omega
  · have hwd := ternarySpreadCode_weightDistribution_three_pow_sub_add hn hn6 hs hs_le hW hidx
    have h1t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
    have hsub_pos : 0 < 3 ^ t - 1 := by omega
    have hpos : 0 < 4 * s * (3 ^ t - 1) := by positivity
    obtain ⟨c, hc, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp
      (hwd ▸ Nat.ne_of_gt hpos)
    exact hwt.symm.trans_le
      (PaperLib.InformationTheory.Cryptography.hammingNorm_le_maxNonzeroWeight hc)

/-- **Violation of the Ashikhmin–Barg condition**: when $n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$,
the $1$-minimal ternary code $\mathscr{C}_f$ satisfies
$w_{\min}(\mathscr{C}_f) / w_{\max}(\mathscr{C}_f) \le 1/3 < 2/3$. -/
theorem ternarySpreadCode_violates_ashikhminBarg {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin (2 * s) → κ} (hidx : Function.Injective idx) :
    ((Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
      (TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) : ℝ) ≤ 1 / 3) ∧
    ((Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
      (TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) n (ternarySpreadFun W idx)) : ℝ) < 2 / 3) := by
  have hlt := ternarySpreadCode_weights_lt hn hn6 hs hs_le
  obtain ⟨_, h3mul, h2s_lt, _⟩ := three_pow_bounds_of_le hn hn6 hs hs_le
  rw [ternarySpreadCode_minDist_eq hn hn6 hs hs_le hW hidx,
    ternarySpreadCode_maxNonzeroWeight_eq hn hn6 hs hs_le hW hidx]
  have hnat : 3 * (2 * s * (3 ^ t - 1)) ≤ 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s := by
    have hmul_le : 3 * (2 * s * (3 ^ t - 1)) ≤ 3 * (2 * s * 3 ^ t) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    omega
  have hmax_pos : (0 : ℝ) < ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s by omega)
  have hle_third : ((2 * s * (3 ^ t - 1) : ℕ) : ℝ) /
      ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hmax_pos (by norm_num)]
    have hreal : (3 : ℝ) * ((2 * s * (3 ^ t - 1) : ℕ) : ℝ) ≤
        ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - 2 * s : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact ⟨hle_third, lt_of_le_of_lt hle_third (by norm_num)⟩

end MinimalityAndAshikhminBarg

/-! ### 5. Concrete Intended-Domain Instantiation ($n = 6, t = 3, s = 2$) -/

section ConcreteWitness

/-- The Desarguesian $3$-spread in $\mathbb{F}_3^6$, consisting of $3^3 + 1 = 28$ pairwise
disjoint $3$-dimensional subspaces. -/
noncomputable def desarguesianSpreadThreeSix :
    Fin 28 → Submodule (ZMod 3) (Fin 6 → ZMod 3) :=
  fun i ↦ SubspaceCode.desarguesianSpread (ZMod 3) (by decide : 1 ≤ 3)
    (finCongr (by rw [ZMod.card]; norm_num) i)

/-- The combined ternary function on $\mathbb{F}_3^6$ built from the first $2s = 4$ subspaces
of the Desarguesian $3$-spread ($t = 3$, $s = 2$). -/
noncomputable def desarguesianTernarySpreadFun (x : Fin 6 → ZMod 3) : ZMod 3 :=
  ternarySpreadFun desarguesianSpreadThreeSix (Fin.castLE (by decide : 2 * 2 ≤ 28)) x

/-- The $[728, 7, 104]_3$ ternary linear code $\mathscr{C}_f$ attached to
`desarguesianTernarySpreadFun`. -/
noncomputable def desarguesianTernarySpreadCode :
    TauCeti.LinearCode (ZMod 3) {x : Fin 6 → ZMod 3 // x ≠ 0} :=
  TauCeti.genericEvalCode (ZMod 3) 6 desarguesianTernarySpreadFun

/-- **Concrete intended-domain witness ($n = 6, t = 3, s = 2$)**: `desarguesianTernarySpreadCode`
is a $1$-minimal $[728, 7, 104]_3$ linear code with $w_{\max} = 509$ and
$w_{\min} / w_{\max} = 104 / 509 \le 1/3 < 2/3$, violating the Ashikhmin–Barg condition. -/
theorem desarguesianTernarySpreadCode_parameters :
    Fintype.card {x : Fin 6 → ZMod 3 // x ≠ 0} = 728 ∧
      Module.finrank (ZMod 3) desarguesianTernarySpreadCode = 7 ∧
      Set.hammingMinDist
        (desarguesianTernarySpreadCode : Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) = 104 ∧
      TauCeti.maxNonzeroWeight desarguesianTernarySpreadCode = 509 ∧
      desarguesianTernarySpreadCode.IsMinimalCode 1 ∧
      ((Set.hammingMinDist
          (desarguesianTernarySpreadCode : Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
        (TauCeti.maxNonzeroWeight desarguesianTernarySpreadCode : ℝ) ≤ 1 / 3) ∧
      ((Set.hammingMinDist
          (desarguesianTernarySpreadCode : Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
        (TauCeti.maxNonzeroWeight desarguesianTernarySpreadCode : ℝ) < 2 / 3) := by
  have hW : SubspaceCode.IsPartialSpreadFamily 3 desarguesianSpreadThreeSix :=
    (SubspaceCode.isPartialSpreadFamily_desarguesianSpread (ZMod 3)
      (by decide : 1 ≤ 3)).comp_injective
      (finCongr (by rw [ZMod.card]; norm_num)).injective
  have hidx : Function.Injective (Fin.castLE (by decide : 2 * 2 ≤ 28)) :=
    Fin.castLE_injective _
  have hmin := ternarySpreadCode_isMinimalCode (n := 6) (t := 3) (s := 2)
    rfl (by decide) (by decide) (by decide) hW hidx
  have hd := ternarySpreadCode_minDist_eq (n := 6) (t := 3) (s := 2)
    rfl (by decide) (by decide) (by decide) hW hidx
  have hmax := ternarySpreadCode_maxNonzeroWeight_eq (n := 6) (t := 3) (s := 2)
    rfl (by decide) (by decide) (by decide) hW hidx
  have hab := ternarySpreadCode_violates_ashikhminBarg (n := 6) (t := 3) (s := 2)
    rfl (by decide) (by decide) (by decide) hW hidx
  exact ⟨hmin.1.trans (by norm_num), hmin.2.1.trans (by norm_num), hd.trans (by norm_num),
    hmax.trans (by norm_num), hmin.2.2, hab.1, hab.2⟩

end ConcreteWitness

end Papers.arxiv_2404_06768

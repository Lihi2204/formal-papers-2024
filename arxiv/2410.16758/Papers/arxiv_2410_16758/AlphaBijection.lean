module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16758.TransposeBranching

import Mathlib.Order.Interval.Finset.Nat

/-!
# Bijections Between Different Values of `α` (`arXiv:2410.16758`, Section 4)

Explicit $\alpha$-shift bijections at $|\mu| = h + \alpha$ and $\alpha$-independence of
$f_{h, \alpha}^\mu = |\mathrm{SYT}_{h, \alpha}(\mu)|$ for all $h + \alpha \le |\mu|$ from Avichai
Cohen and Shaul Zemel (`arXiv:2410.16758`, `main.tex`), under
standard Lean axioms. Cells `(i, j) : ℕ × ℕ` and labels `Fin μ.card` are 0-indexed (`m - 1`).

## Main declarations
* `restrictedSYT_eq_pred_of_le_one`, `mem_restrictedSYT_pred_iff_of_mem_restrictedSYT`,
  `mem_restrictedSYT_iff_of_mem_restrictedSYT_pred`: $h \le 1$ equality and intersection criteria.
* `decreaseAlphaParam`, `increaseAlphaParam`, `decreaseAlphaPerm`, `increaseAlphaPerm`,
  `decreaseAlphaTableau`, `increaseAlphaTableau`: parameters $q, p$ and general-$|\mu|$ maps.
* `isCorner_cellOf_decreaseAlphaParam`, `decreaseAlphaBase`, `increaseAlphaBase`,
  `alphaShiftBaseEquiv`, `restrictedStandardCount_eq_pred_of_card_eq`: base-case bijections.
* `restrictedStandardCount_eq_pred`, `restrictedStandardCount_eq_zero_right`,
  `restrictedStandardCount_eq_of_add_le_card`, `restrictedStandardCount_ofPartition_eq_of_add_le`:
  independence of $f_{h, \alpha}^\mu$ from $\alpha$ across $0 \le \alpha \le |\mu| - h$.

## Source correspondence
Source: `main.tex` (`\label{Bijections}`, lines 373–503):
`\label{mapredalpha}`, `\label{qalphaIC}`, `\label{decalpha}`, `\label{mapincalpha}`,
`\label{enlalpha}`, `\label{relspq}`, `\label{invmaps}`, `\label{samesize}`,
`\label{indepofalpha}`, and underlying formulas of `\label{genmaps}`.
-/

public section

namespace Papers.arxiv_2410_16758

open YoungDiagram TauCeti
open scoped BigOperators Nat

private theorem rowIndex_mk_congr {μ : YoungDiagram} {T : StandardYoungTableau μ} (a b : ℕ)
    {ha : a < μ.card} (hb : b < μ.card := by omega) (h : a = b := by omega) :
    rowIndex T ⟨a, ha⟩ = rowIndex T ⟨b, hb⟩ := congrArg (rowIndex T) (Fin.ext h)
private theorem colIndex_mk_congr {μ : YoungDiagram} {T : StandardYoungTableau μ} (a b : ℕ)
    {ha : a < μ.card} (hb : b < μ.card := by omega) (h : a = b := by omega) :
    colIndex T ⟨a, ha⟩ = colIndex T ⟨b, hb⟩ := congrArg (colIndex T) (Fin.ext h)
private theorem fin_lt_of_step {n h b : ℕ} (f : Fin n → ℕ) (hb : b + h ≤ n)
    (hs : ∀ k (hk : k + 1 < h), f ⟨b + k, by omega⟩ < f ⟨b + k + 1, by omega⟩)
    {i j : ℕ} (hij : i < j) (hj : j < h) : f ⟨b + i, by omega⟩ < f ⟨b + j, by omega⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [show (⟨b + (j + 1), by omega⟩ : Fin n) = ⟨b + j + 1, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hs i hj
    · exact (ih hlt (Nat.lt_of_succ_lt hj)).trans (hs j hj)

/-! ### Difference-Set Characterizations -/
section DifferenceCharacterization
variable {μ : YoungDiagram} {h α : ℕ} {T : StandardYoungTableau μ}

theorem add_le_of_mem_restrictedSYT (hT : T ∈ restrictedSYT μ h α) : h + α ≤ μ.card :=
  (mem_restrictedSYT.mp hT).add_le_card
/-- When `h ≤ 1`, `h + α ≤ μ.card`, and `0 < α`, both restricted sets equal `Finset.univ`. -/
theorem restrictedSYT_eq_pred_of_le_one (hh : h ≤ 1) (hle : h + α ≤ μ.card) (hα : 0 < α) :
    restrictedSYT μ h α = restrictedSYT μ h (α - 1) := by
  rcases h with _ | _ | h
  · rw [restrictedSYT_zero (by omega), restrictedSYT_zero (by omega)]
  · rw [restrictedSYT_one hle, restrictedSYT_one (by omega)]
  · omega
theorem two_le_of_mem_restrictedSYT_of_notMem_pred (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : 2 ≤ h := by
  by_contra! hh
  exact hnot (restrictedSYT_eq_pred_of_le_one (by omega) (add_le_of_mem_restrictedSYT hT) hα ▸ hT)
/-- Single-inequality criterion for `T ∈ restrictedSYT μ h α` to lie in `(h, α - 1)`. -/
theorem mem_restrictedSYT_pred_iff_of_mem_restrictedSYT (hh : 2 ≤ h) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h α) : T ∈ restrictedSYT μ h (α - 1) ↔
      rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ <
        rowIndex T ⟨α, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  obtain ⟨hle, hstep⟩ := isRowIncreasing_iff.mp (mem_restrictedSYT.mp hT)
  rw [mem_restrictedSYT, isRowIncreasing_iff_of_le (by omega)]
  refine ⟨fun hpred ↦ ?_, fun hfirst i hi ↦ ?_⟩
  · have h0 := hpred 0 (by omega)
    rwa [rowIndex_mk_congr (α - 1 + 0) (α - 1), rowIndex_mk_congr (α - 1 + 0 + 1) α] at h0
  · rcases i with _ | j
    · rwa [rowIndex_mk_congr (α - 1 + 0) (α - 1), rowIndex_mk_congr (α - 1 + 0 + 1) α]
    · rw [rowIndex_mk_congr (α - 1 + (j + 1)) (α + j),
        rowIndex_mk_congr (α - 1 + (j + 1) + 1) (α + j + 1)]; exact hstep j (by omega)
theorem rowIndex_le_pred_of_mem_restrictedSYT_of_notMem_pred (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h α) (hnot : T ∉ restrictedSYT μ h (α - 1)) :
    rowIndex T ⟨α, by have := add_le_of_mem_restrictedSYT hT; have :=
        two_le_of_mem_restrictedSYT_of_notMem_pred hα hT hnot; omega⟩ ≤
      rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ :=
  not_lt.mp ((mem_restrictedSYT_pred_iff_of_mem_restrictedSYT
    (two_le_of_mem_restrictedSYT_of_notMem_pred hα hT hnot) hα hT).mpr.mt hnot)
theorem two_le_of_mem_restrictedSYT_pred_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) : 2 ≤ h := by
  by_contra! hh; exact hnot ((restrictedSYT_eq_pred_of_le_one (by omega) hle hα).symm ▸ hT)
/-- Single-inequality criterion for `T ∈ restrictedSYT μ h (α - 1)` to lie in `(h, α)`. -/
theorem mem_restrictedSYT_iff_of_mem_restrictedSYT_pred (hh : 2 ≤ h) (hα : 0 < α)
    (hle : h + α ≤ μ.card) (hT : T ∈ restrictedSYT μ h (α - 1)) :
    T ∈ restrictedSYT μ h α ↔
      rowIndex T ⟨h + α - 2, by omega⟩ < rowIndex T ⟨h + α - 1, by omega⟩ := by
  obtain ⟨_, hstep⟩ := isRowIncreasing_iff.mp (mem_restrictedSYT.mp hT)
  rw [mem_restrictedSYT, isRowIncreasing_iff_of_le hle]
  refine ⟨fun hcurr ↦ ?_, fun hlast i hi ↦ ?_⟩
  · have hl := hcurr (h - 2) (by omega)
    rwa [rowIndex_mk_congr (α + (h - 2)) (h + α - 2),
      rowIndex_mk_congr (α + (h - 2) + 1) (h + α - 1)] at hl
  · rcases eq_or_lt_of_le (show i + 2 ≤ h by omega) with rfl | hlt
    · rwa [rowIndex_mk_congr (α + i) (i + 2 + α - 2),
        rowIndex_mk_congr (α + i + 1) (i + 2 + α - 1)]
    · rw [rowIndex_mk_congr (α + i) (α - 1 + (i + 1)),
        rowIndex_mk_congr (α + i + 1) (α - 1 + (i + 1) + 1)]; exact hstep (i + 1) (by omega)
theorem rowIndex_last_le_of_mem_restrictedSYT_pred_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    rowIndex T ⟨h + α - 1, by omega⟩ ≤ rowIndex T ⟨h + α - 2, by
      have := two_le_of_mem_restrictedSYT_pred_of_notMem hle hα hT hnot; omega⟩ :=
  not_lt.mp ((mem_restrictedSYT_iff_of_mem_restrictedSYT_pred
    (two_le_of_mem_restrictedSYT_pred_of_notMem hle hα hT hnot) hα hle hT).mpr.mt hnot)
end DifferenceCharacterization

/-! ### Extremal Parameters, Label Permutations, and Underlying Tableau Maps -/
section TableauMaps
variable {μ : YoungDiagram} {h α : ℕ} {T : StandardYoungTableau μ}

private def decreaseAlphaSet (hα : 0 < α) (T : StandardYoungTableau μ)
    (hT : T ∈ restrictedSYT μ h α) : Finset ℕ := (Finset.Icc 1 h).filter fun i ↦ if hi : i ≤ h then
  rowIndex T ⟨α - 1 + i, by have := add_le_of_mem_restrictedSYT hT; omega⟩ ≤
    rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ else False
private theorem decreaseAlphaSet_nonempty (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : (decreaseAlphaSet hα T hT).Nonempty := by
  have hh := two_le_of_mem_restrictedSYT_of_notMem_pred hα hT hnot
  have hle := add_le_of_mem_restrictedSYT hT
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
  split_ifs <;> try omega
  rw [rowIndex_mk_congr (α - 1 + 1) α]
  exact rowIndex_le_pred_of_mem_restrictedSYT_of_notMem_pred hα hT hnot
/-- **The parameter $q = \max\{1 \le i \le h \mid R_T(\alpha - 1 + i) \le R_T(\alpha - 1)\}$.** -/
def decreaseAlphaParam (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : ℕ :=
  (decreaseAlphaSet hα T hT).max' (decreaseAlphaSet_nonempty hα hT hnot)
theorem one_le_decreaseAlphaParam (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : 1 ≤ decreaseAlphaParam hα hT hnot :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1).1
theorem decreaseAlphaParam_le (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : decreaseAlphaParam hα hT hnot ≤ h :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1).2
theorem rowIndex_decreaseAlphaParam_le (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : rowIndex T ⟨α - 1 + decreaseAlphaParam hα hT hnot, by
      have := add_le_of_mem_restrictedSYT hT; have := decreaseAlphaParam_le hα hT hnot; omega⟩ ≤
    rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  have hmem := (Finset.mem_filter.mp (Finset.max'_mem _ (decreaseAlphaSet_nonempty hα hT hnot))).2
  change (if hi : decreaseAlphaParam hα hT hnot ≤ h then _ else False) at hmem
  have := decreaseAlphaParam_le hα hT hnot; split_ifs at hmem; exact hmem
theorem rowIndex_lt_of_decreaseAlphaParam_lt (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) {i : ℕ} (hq : decreaseAlphaParam hα hT hnot < i)
    (hi : i ≤ h) : rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ <
      rowIndex T ⟨α - 1 + i, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  by_contra! hle_row; have := one_le_decreaseAlphaParam hα hT hnot
  refine (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩, ?_⟩)).not_gt
    hq; split_ifs; exact hle_row
/-- Uniqueness characterization of `decreaseAlphaParam` among integers `q ∈ [1, h]`. -/
theorem decreaseAlphaParam_eq_iff (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q ≤ h) :
    decreaseAlphaParam hα hT hnot = q ↔
      rowIndex T ⟨α - 1 + q, by have := add_le_of_mem_restrictedSYT hT; omega⟩ ≤
        rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ ∧
      ∀ (i : ℕ) (hi : i ≤ h), q < i →
        rowIndex T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ <
          rowIndex T ⟨α - 1 + i, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨hrow, hmax⟩ ↦ ?_⟩
  · subst h; exact ⟨rowIndex_decreaseAlphaParam_le hα hT hnot,
      fun i hi hlt ↦ rowIndex_lt_of_decreaseAlphaParam_lt hα hT hnot hlt hi⟩
  · rcases lt_trichotomy (decreaseAlphaParam hα hT hnot) q with hlt | heq | hgt
    · exact absurd hrow (rowIndex_lt_of_decreaseAlphaParam_lt hα hT hnot hlt hqh).not_ge
    · exact heq
    · exact absurd (rowIndex_decreaseAlphaParam_le hα hT hnot)
        (hmax _ (decreaseAlphaParam_le hα hT hnot) hgt).not_ge

private def increaseAlphaSet (hle : h + α ≤ μ.card) (hα : 0 < α) (T : StandardYoungTableau μ) :
    Finset ℕ := (Finset.range h).filter fun i ↦
  if hi : i < h then rowIndex T ⟨h + α - 1, by omega⟩ ≤ rowIndex T ⟨α - 1 + i, by omega⟩ else False
private theorem increaseAlphaSet_nonempty (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    (increaseAlphaSet hle hα T).Nonempty := by
  have hh := two_le_of_mem_restrictedSYT_pred_of_notMem hle hα hT hnot
  refine ⟨h - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  split_ifs <;> try omega
  rw [rowIndex_mk_congr (α - 1 + (h - 1)) (h + α - 2)]
  exact rowIndex_last_le_of_mem_restrictedSYT_pred_of_notMem hle hα hT hnot
/-- **The parameter $p = \min\{0 \le i < h \mid R_T(h + \alpha - 1) \le R_T(\alpha - 1 + i)\}$.** -/
def increaseAlphaParam (hle : h + α ≤ μ.card) (hα : 0 < α) (hT : T ∈ restrictedSYT μ h (α - 1))
    (hnot : T ∉ restrictedSYT μ h α) : ℕ :=
  (increaseAlphaSet hle hα T).min' (increaseAlphaSet_nonempty hle hα hT hnot)
theorem increaseAlphaParam_lt (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    increaseAlphaParam hle hα hT hnot < h :=
  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
theorem rowIndex_last_le_increaseAlphaParam (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    rowIndex T ⟨h + α - 1, by omega⟩ ≤ rowIndex T ⟨α - 1 + increaseAlphaParam hle hα hT hnot, by
      have := increaseAlphaParam_lt hle hα hT hnot; omega⟩ := by
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _
    (increaseAlphaSet_nonempty hle hα hT hnot))).2
  change (if hi : increaseAlphaParam hle hα hT hnot < h then _ else False) at hmem
  have := increaseAlphaParam_lt hle hα hT hnot; split_ifs at hmem; exact hmem
theorem rowIndex_lt_last_of_lt_increaseAlphaParam (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) {i : ℕ}
    (hi : i < increaseAlphaParam hle hα hT hnot) :
    rowIndex T ⟨α - 1 + i, by have := increaseAlphaParam_lt hle hα hT hnot; omega⟩ <
      rowIndex T ⟨h + α - 1, by omega⟩ := by
  by_contra! hle_row; have := increaseAlphaParam_lt hle hα hT hnot
  refine (Finset.min'_le _ i
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)).not_gt hi
  split_ifs <;> first | exact hle_row | omega
/-- Uniqueness characterization of `increaseAlphaParam` among integers `p < h`. -/
theorem increaseAlphaParam_eq_iff (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) {p : ℕ} (hp : p < h) :
    increaseAlphaParam hle hα hT hnot = p ↔
      rowIndex T ⟨h + α - 1, by omega⟩ ≤ rowIndex T ⟨α - 1 + p, by omega⟩ ∧
      ∀ (i : ℕ) (hi : i < p),
        rowIndex T ⟨α - 1 + i, by omega⟩ < rowIndex T ⟨h + α - 1, by omega⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨hrow, hmin⟩ ↦ ?_⟩
  · subst h; exact ⟨rowIndex_last_le_increaseAlphaParam hle hα hT hnot,
      fun i hi ↦ rowIndex_lt_last_of_lt_increaseAlphaParam hle hα hT hnot hi⟩
  · rcases lt_trichotomy (increaseAlphaParam hle hα hT hnot) p with hlt | heq | hgt
    · exact absurd (rowIndex_last_le_increaseAlphaParam hle hα hT hnot) (hmin _ hlt).not_ge
    · exact heq
    · exact absurd hrow (rowIndex_lt_last_of_lt_increaseAlphaParam hle hα hT hnot hgt).not_ge

private def decreaseAlphaPermFun (hle : h + α ≤ μ.card) (q : ℕ) (hqh : q ≤ h) (m : Fin μ.card) :
    Fin μ.card := if hm : m.val < α - 1 ∨ h + α ≤ m.val then m
  else if m.val = α + q - 2 then ⟨α - 1, by omega⟩
  else if hm_last : m.val = h + α - 1 then ⟨α + q - 1, by omega⟩ else ⟨m.val + 1, by omega⟩
private def increaseAlphaPermFun (hle : h + α ≤ μ.card) (p : ℕ) (hp : p < h) (m : Fin μ.card) :
    Fin μ.card := if hm : m.val < α - 1 ∨ h + α ≤ m.val then m
  else if hm_first : m.val = α - 1 then ⟨α - 1 + p, by omega⟩
  else if m.val = α + p then ⟨h + α - 1, by omega⟩ else ⟨m.val - 1, by omega⟩
/-- **Label permutation for $\varphi_{\mu, h, \alpha}$ (`1 ≤ q ≤ h`).** -/
def decreaseAlphaPerm (hle : h + α ≤ μ.card) (hα : 0 < α) (q : ℕ) (hq1 : 1 ≤ q) (hqh : q ≤ h) :
    Equiv.Perm (Fin μ.card) where
  toFun := decreaseAlphaPermFun hle q hqh
  invFun := increaseAlphaPermFun hle (q - 1) (by omega)
  left_inv m := by
    simp only [decreaseAlphaPermFun, increaseAlphaPermFun]; split_ifs
    all_goals first | rfl | (ext; dsimp at *; omega)
  right_inv m := by
    unfold increaseAlphaPermFun; split_ifs <;> simp only [decreaseAlphaPermFun] <;> split_ifs
    all_goals first | rfl | (ext; dsimp at *; omega)
/-- **Label permutation for $\phi_{\mu, h, \alpha}$ (`p < h`).** -/
def increaseAlphaPerm (hle : h + α ≤ μ.card) (hα : 0 < α) (p : ℕ) (hp : p < h) :
    Equiv.Perm (Fin μ.card) where
  toFun := increaseAlphaPermFun hle p hp
  invFun := decreaseAlphaPermFun hle (p + 1) (by omega)
  left_inv m := by
    unfold increaseAlphaPermFun; split_ifs <;> simp only [decreaseAlphaPermFun] <;> split_ifs
    all_goals first | rfl | (ext; dsimp at *; omega)
  right_inv m := by
    simp only [decreaseAlphaPermFun, increaseAlphaPermFun]; split_ifs
    all_goals first | rfl | (ext; dsimp at *; omega)
theorem decreaseAlphaPerm_apply (hle : h + α ≤ μ.card) (hα : 0 < α) (q : ℕ)
    (hq1 : 1 ≤ q) (hqh : q ≤ h) (m : Fin μ.card) : decreaseAlphaPerm hle hα q hq1 hqh m =
      if hm : m.val < α - 1 ∨ h + α ≤ m.val then m
      else if m.val = α + q - 2 then ⟨α - 1, by omega⟩
      else if hm_last : m.val = h + α - 1 then ⟨α + q - 1, by omega⟩
      else ⟨m.val + 1, by omega⟩ := (rfl)
theorem increaseAlphaPerm_apply (hle : h + α ≤ μ.card) (hα : 0 < α) (p : ℕ) (hp : p < h)
    (m : Fin μ.card) : increaseAlphaPerm hle hα p hp m =
      if m.val < α - 1 ∨ h + α ≤ m.val then m
      else if m.val = α - 1 then ⟨α - 1 + p, by omega⟩
      else if m.val = α + p then ⟨h + α - 1, by omega⟩
      else ⟨m.val - 1, by have := m.isLt; omega⟩ := by
  change increaseAlphaPermFun hle p hp m = _; simp only [increaseAlphaPermFun]; split_ifs <;> rfl
@[scoped simp] theorem decreaseAlphaPerm_symm (hle : h + α ≤ μ.card) (hα : 0 < α) (q : ℕ)
    (hq1 : 1 ≤ q) (hqh : q ≤ h) :
    (decreaseAlphaPerm hle hα q hq1 hqh).symm = increaseAlphaPerm hle hα (q - 1) (by omega) :=
  Equiv.ext fun _ ↦ rfl
@[scoped simp] theorem increaseAlphaPerm_symm (hle : h + α ≤ μ.card) (hα : 0 < α) (p : ℕ)
    (hp : p < h) : (increaseAlphaPerm hle hα p hp).symm =
      decreaseAlphaPerm hle hα (p + 1) (by omega) (by omega) := Equiv.ext fun _ ↦ rfl
theorem decreaseAlphaPerm_of_ge (hle : h + α ≤ μ.card) (hα : 0 < α) (q : ℕ)
    (hq1 : 1 ≤ q) (hqh : q ≤ h) {m : Fin μ.card} (hm : h + α ≤ m.val) :
    decreaseAlphaPerm hle hα q hq1 hqh m = m := by
  rw [decreaseAlphaPerm_apply]; split_ifs <;> first | rfl | omega
theorem increaseAlphaPerm_of_ge (hle : h + α ≤ μ.card) (hα : 0 < α) (p : ℕ) (hp : p < h)
    {m : Fin μ.card} (hm : h + α ≤ m.val) : increaseAlphaPerm hle hα p hp m = m := by
  rw [increaseAlphaPerm_apply]; split_ifs <;> first | rfl | omega
private theorem decreaseAlphaPerm_mk_eq {hle : h + α ≤ μ.card} {hα : 0 < α} {q : ℕ}
    {hq1 : 1 ≤ q} {hqh : q ≤ h} (m : Fin μ.card) (k : ℕ) (hk : k < μ.card := by omega)
    (h : (decreaseAlphaPermFun hle q hqh m).val = k := by
      simp only [decreaseAlphaPermFun]; split_ifs <;> (try dsimp at *) <;> omega) :
    decreaseAlphaPerm hle hα q hq1 hqh m = ⟨k, hk⟩ := Fin.ext h
private theorem increaseAlphaPerm_mk_eq {hle : h + α ≤ μ.card} {hα : 0 < α} {p : ℕ} {hp : p < h}
    (m : Fin μ.card) (k : ℕ) (hk : k < μ.card := by omega)
    (h : (increaseAlphaPermFun hle p hp m).val = k := by
      simp only [increaseAlphaPermFun]; split_ifs <;> (try dsimp at *) <;> omega) :
    increaseAlphaPerm hle hα p hp m = ⟨k, hk⟩ := Fin.ext h
/-- Instantiated label permutation of `T ∈ restrictedSYT μ h α \ restrictedSYT μ h (α - 1)`. -/
abbrev decreaseAlphaPermOf (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) : Equiv.Perm (Fin μ.card) :=
  decreaseAlphaPerm (add_le_of_mem_restrictedSYT hT) hα (decreaseAlphaParam hα hT hnot)
    (one_le_decreaseAlphaParam hα hT hnot) (decreaseAlphaParam_le hα hT hnot)
/-- Instantiated label permutation of `T ∈ restrictedSYT μ h (α - 1) \ restrictedSYT μ h α`. -/
abbrev increaseAlphaPermOf (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    Equiv.Perm (Fin μ.card) :=
  increaseAlphaPerm hle hα (increaseAlphaParam hle hα hT hnot)
    (increaseAlphaParam_lt hle hα hT hnot)
/-- **Underlying `YoungTableau μ` map $\varphi_{\mu, h, \alpha}$ for $h + \alpha \le |\mu|$.** -/
def decreaseAlphaTableau (hα : 0 < α) (T : StandardYoungTableau μ)
    (hT : T ∈ restrictedSYT μ h α) : YoungTableau μ :=
  if hmem : IsRowIncreasing h (α - 1) T then T.toTableau
  else T.toTableau.trans (decreaseAlphaPermOf hα hT (mt mem_restrictedSYT.mp hmem)).symm
theorem decreaseAlphaTableau_def (hα : 0 < α) (T : StandardYoungTableau μ)
    (hT : T ∈ restrictedSYT μ h α) : decreaseAlphaTableau hα T hT =
      if hmem : IsRowIncreasing h (α - 1) T then T.toTableau
      else T.toTableau.trans (decreaseAlphaPermOf hα hT (mt mem_restrictedSYT.mp hmem)).symm :=
  (rfl)
theorem decreaseAlphaTableau_of_mem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hmem : T ∈ restrictedSYT μ h (α - 1)) : decreaseAlphaTableau hα T hT = T.toTableau := by
  have hir := mem_restrictedSYT.mp hmem; rw [decreaseAlphaTableau_def]; split_ifs; rfl
theorem decreaseAlphaTableau_of_notMem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) :
    decreaseAlphaTableau hα T hT = T.toTableau.trans (decreaseAlphaPermOf hα hT hnot).symm := by
  have hir : ¬ IsRowIncreasing h (α - 1) T := mt mem_restrictedSYT.mpr hnot
  rw [decreaseAlphaTableau_def]; split_ifs; rfl
theorem symm_decreaseAlphaTableau_of_notMem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    ((decreaseAlphaTableau hα T hT).symm m : ℕ × ℕ) = cellOf T (decreaseAlphaPermOf hα hT hnot m) :=
  by rw [decreaseAlphaTableau_of_notMem hα hT hnot, cellOf_def]; rfl
/-- Four-branch cell formula for `decreaseAlphaTableau` outside `restrictedSYT μ h (α - 1)`. -/
theorem symm_decreaseAlphaTableau_piecewise (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    ((decreaseAlphaTableau hα T hT).symm m : ℕ × ℕ) =
      if hm : m.val < α - 1 ∨ h + α ≤ m.val then cellOf T m
      else if m.val = α + decreaseAlphaParam hα hT hnot - 2 then
        cellOf T ⟨α - 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩
      else if hm_last : m.val = h + α - 1 then cellOf T ⟨α + decreaseAlphaParam hα hT hnot - 1, by
        have := add_le_of_mem_restrictedSYT hT; have := one_le_decreaseAlphaParam hα hT hnot
        have := decreaseAlphaParam_le hα hT hnot; omega⟩
      else cellOf T ⟨m.val + 1, by have := add_le_of_mem_restrictedSYT hT; omega⟩ := by
  rw [symm_decreaseAlphaTableau_of_notMem hα hT hnot, decreaseAlphaPerm_apply]; split_ifs <;> rfl
theorem rowIndex_decreaseAlphaTableau_of_notMem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) m =
      rowIndex T (decreaseAlphaPermOf hα hT hnot m) := by
  rw [YoungTableau.rowIndex_def, symm_decreaseAlphaTableau_of_notMem hα hT hnot, fst_cellOf]
theorem colIndex_decreaseAlphaTableau_of_notMem (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    (hnot : T ∉ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    YoungTableau.colIndex (decreaseAlphaTableau hα T hT) m =
      colIndex T (decreaseAlphaPermOf hα hT hnot m) := by
  rw [YoungTableau.colIndex_def, symm_decreaseAlphaTableau_of_notMem hα hT hnot, snd_cellOf]
theorem symm_decreaseAlphaTableau_of_ge (hα : 0 < α) (hT : T ∈ restrictedSYT μ h α)
    {m : Fin μ.card} (hm : h + α ≤ m.val) :
    ((decreaseAlphaTableau hα T hT).symm m : ℕ × ℕ) = cellOf T m := by
  by_cases hmem : T ∈ restrictedSYT μ h (α - 1)
  · rw [decreaseAlphaTableau_of_mem hα hT hmem, cellOf_def]
  · rw [symm_decreaseAlphaTableau_of_notMem hα hT hmem, decreaseAlphaPerm_of_ge _ hα _ _ _ hm]
/-- **Underlying `YoungTableau μ` map $\phi_{\mu, h, \alpha}$ for $h + \alpha \le |\mu|$.** -/
def increaseAlphaTableau (hle : h + α ≤ μ.card) (hα : 0 < α) (T : StandardYoungTableau μ)
    (hT : T ∈ restrictedSYT μ h (α - 1)) : YoungTableau μ :=
  if hmem : IsRowIncreasing h α T then T.toTableau
  else T.toTableau.trans (increaseAlphaPermOf hle hα hT (mt mem_restrictedSYT.mp hmem)).symm
theorem increaseAlphaTableau_def (hle : h + α ≤ μ.card) (hα : 0 < α)
    (T : StandardYoungTableau μ) (hT : T ∈ restrictedSYT μ h (α - 1)) :
    increaseAlphaTableau hle hα T hT = if hmem : IsRowIncreasing h α T then T.toTableau
      else T.toTableau.trans (increaseAlphaPermOf hle hα hT (mt mem_restrictedSYT.mp hmem)).symm :=
  (rfl)
theorem increaseAlphaTableau_of_mem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hmem : T ∈ restrictedSYT μ h α) :
    increaseAlphaTableau hle hα T hT = T.toTableau := by
  have hir := mem_restrictedSYT.mp hmem; rw [increaseAlphaTableau_def]; split_ifs; rfl
theorem increaseAlphaTableau_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    increaseAlphaTableau hle hα T hT =
      T.toTableau.trans (increaseAlphaPermOf hle hα hT hnot).symm := by
  have hir : ¬ IsRowIncreasing h α T := mt mem_restrictedSYT.mpr hnot
  rw [increaseAlphaTableau_def]; split_ifs; rfl
theorem symm_increaseAlphaTableau_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) (m : Fin μ.card) :
    ((increaseAlphaTableau hle hα T hT).symm m : ℕ × ℕ) =
      cellOf T (increaseAlphaPermOf hle hα hT hnot m) := by
  rw [increaseAlphaTableau_of_notMem hle hα hT hnot, cellOf_def]; rfl
/-- Four-branch cell formula for `increaseAlphaTableau` outside `restrictedSYT μ h α`. -/
theorem symm_increaseAlphaTableau_piecewise (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) (m : Fin μ.card) :
    ((increaseAlphaTableau hle hα T hT).symm m : ℕ × ℕ) =
      if m.val < α - 1 ∨ h + α ≤ m.val then cellOf T m
      else if m.val = α - 1 then cellOf T ⟨α - 1 + increaseAlphaParam hle hα hT hnot, by
        have := increaseAlphaParam_lt hle hα hT hnot; omega⟩
      else if m.val = α + increaseAlphaParam hle hα hT hnot then cellOf T ⟨h + α - 1, by omega⟩
      else cellOf T ⟨m.val - 1, by have := m.isLt; omega⟩ := by
  rw [symm_increaseAlphaTableau_of_notMem hle hα hT hnot, increaseAlphaPerm_apply]; split_ifs <;>
    rfl
theorem rowIndex_increaseAlphaTableau_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) (m : Fin μ.card) :
    YoungTableau.rowIndex (increaseAlphaTableau hle hα T hT) m =
      rowIndex T (increaseAlphaPermOf hle hα hT hnot m) := by
  rw [YoungTableau.rowIndex_def, symm_increaseAlphaTableau_of_notMem hle hα hT hnot, fst_cellOf]
theorem colIndex_increaseAlphaTableau_of_notMem (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) (m : Fin μ.card) :
    YoungTableau.colIndex (increaseAlphaTableau hle hα T hT) m =
      colIndex T (increaseAlphaPermOf hle hα hT hnot m) := by
  rw [YoungTableau.colIndex_def, symm_increaseAlphaTableau_of_notMem hle hα hT hnot, snd_cellOf]
theorem symm_increaseAlphaTableau_of_ge (hle : h + α ≤ μ.card) (hα : 0 < α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) {m : Fin μ.card} (hm : h + α ≤ m.val) :
    ((increaseAlphaTableau hle hα T hT).symm m : ℕ × ℕ) = cellOf T m := by
  by_cases hmem : T ∈ restrictedSYT μ h α
  · rw [increaseAlphaTableau_of_mem hle hα hT hmem, cellOf_def]
  · rw [symm_increaseAlphaTableau_of_notMem hle hα hT hmem, increaseAlphaPerm_of_ge hle hα _ _ hm]
end TableauMaps

/-! ### Inner-Corner Property and Base-Case Bijections (`μ.card = h + α`) -/
section BaseCaseBijections
variable {μ : YoungDiagram} {h α : ℕ} {T : StandardYoungTableau μ}

private theorem colIndex_add_one_eq_rowLen_of_forall_gt {m : Fin μ.card}
    (hgt : ∀ z : Fin μ.card, m < z → rowIndex T m < rowIndex T z) :
    colIndex T m + 1 = μ.rowLen (rowIndex T m) := by
  have hlt := colIndex_lt_rowLen T m; by_contra hne
  have hmem : (rowIndex T m, colIndex T m + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hm_lt : m < T ⟨(rowIndex T m, colIndex T m + 1), hmem⟩ := by
    have hs := T.row_strict (Nat.lt_succ_self (colIndex T m)) hmem
    rwa [apply_rowIndex_colIndex T m] at hs
  exact lt_irrefl _ ((rowIndex_apply T ⟨_, hmem⟩) ▸ hgt _ hm_lt)
/-- At `μ.card = h + α`, every restricted entry `α + j` (`j < h`) is rightmost in its row. -/
theorem colIndex_add_one_eq_rowLen_of_mem_restrictedSYT (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) {j : ℕ} (hj : j < h) :
    colIndex T ⟨α + j, by omega⟩ + 1 = μ.rowLen (rowIndex T ⟨α + j, by omega⟩) :=
  colIndex_add_one_eq_rowLen_of_forall_gt fun z hmz ↦ by
    have : z.val < h + α := hcard ▸ z.isLt; have : α + j < z.val := hmz
    rw [show z = ⟨α + (z.val - α), by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)
/-- **Inner-corner property of $v_T(q + \alpha)$ at $|\mu| = h + \alpha$.** -/
theorem isCorner_cellOf_decreaseAlphaParam (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (hnot : T ∉ restrictedSYT μ h (α - 1)) :
    YoungDiagram.IsCorner μ (cellOf T ⟨α - 1 + decreaseAlphaParam hα hT hnot, by
      have := decreaseAlphaParam_le hα hT hnot; omega⟩) := by
  let q := decreaseAlphaParam hα hT hnot
  have hq1 := one_le_decreaseAlphaParam hα hT hnot; have hqh := decreaseAlphaParam_le hα hT hnot
  let mq : Fin μ.card := ⟨α - 1 + q, by omega⟩
  rw [YoungDiagram.isCorner_def, fst_cellOf, snd_cellOf]
  refine ⟨cellOf_mem T mq, ?_, fun hbelow ↦ ?_⟩
  · rw [YoungDiagram.mem_iff_lt_rowLen, colIndex_mk_congr (α - 1 + q) (α + (q - 1)),
      rowIndex_mk_congr (α - 1 + q) (α + (q - 1)),
      ← colIndex_add_one_eq_rowLen_of_mem_restrictedSYT hcard hT (j := q - 1) (by omega)]; omega
  · let r := rowIndex T mq; let c := colIndex T mq; let z : Fin μ.card := T ⟨(r + 1, c), hbelow⟩
    have hrz : rowIndex T z = r + 1 := rowIndex_apply T ⟨(r + 1, c), hbelow⟩
    have hmq_lt_z : α - 1 + q < z.val := by
      change mq < z; have hs := T.col_strict (Nat.lt_succ_self r) hbelow
      rwa [apply_rowIndex_colIndex T mq] at hs
    have hz_lt : z.val < h + α := hcard ▸ z.isLt; have hq_lt_h : q < h := by omega
    let mq1 : Fin μ.card := ⟨α + q, by omega⟩
    have hz_eq : z = mq1 := Fin.ext <| by
      change z.val = α + q; by_contra hne
      have hr1 : r < rowIndex T mq1 := by
        change rowIndex T mq < rowIndex T mq1; rw [rowIndex_mk_congr (α - 1 + q) (α + (q - 1))]
        exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) hq_lt_h
      have hr2 : rowIndex T mq1 < rowIndex T z := by
        rw [show z = ⟨α + (z.val - α), by omega⟩ from Fin.ext (by dsimp; omega)]
        exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)
      omega
    have hrmq1 : rowIndex T mq1 = r + 1 := hz_eq ▸ hrz; let m0 : Fin μ.card := ⟨α - 1, by omega⟩
    have hrm0_ge : r ≤ rowIndex T m0 := rowIndex_decreaseAlphaParam_le hα hT hnot
    have hrm0_lt : rowIndex T m0 < r + 1 := by
      have hlt := rowIndex_lt_of_decreaseAlphaParam_lt hα hT hnot (i := q + 1) (by omega) hq_lt_h
      rwa [rowIndex_mk_congr (α - 1 + (q + 1)) (α + q), hrmq1] at hlt
    have hcm0_lt : colIndex T m0 < c := (rowIndex_lt_or_colIndex_lt_of_lt T
      (Fin.lt_def.mpr (show α - 1 < α - 1 + q by omega))).resolve_left (by omega)
    have hdiag : (r + 1, colIndex T m0) ∈ μ := μ.up_left_mem le_rfl hcm0_lt.le hbelow
    let w : Fin μ.card := T ⟨(r + 1, colIndex T m0), hdiag⟩
    have hrw : rowIndex T w = r + 1 := rowIndex_apply T ⟨(r + 1, colIndex T m0), hdiag⟩
    have hm0_val : α - 1 < w.val := by
      change m0 < w; have hs := T.col_strict (show rowIndex T m0 < r + 1 by omega) hdiag
      rwa [apply_rowIndex_colIndex T m0] at hs
    have hw_val : w.val < α + q := by
      change w < mq1; rw [← hz_eq]; exact T.row_strict hcm0_lt hbelow
    rcases eq_or_lt_of_le (show w.val ≤ α - 1 + q by omega) with hweq | hwlt
    · rw [show w = mq from Fin.ext hweq] at hrw; change r = r + 1 at hrw; omega
    · have hrw_lt : rowIndex T w < r := by
        change rowIndex T w < rowIndex T mq
        rw [show w = ⟨α + (w.val - α), by omega⟩ from Fin.ext (by dsimp; omega),
          rowIndex_mk_congr (α - 1 + q) (α + (q - 1))]
        exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)
      omega

private theorem rowIndex_decreaseAlphaTableau_step (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (hnot : T ∉ restrictedSYT μ h (α - 1)) {i : ℕ} (hi : i + 1 < h) :
    rowIndex T (decreaseAlphaPermOf hα hT hnot ⟨α - 1 + i, by omega⟩) <
      rowIndex T (decreaseAlphaPermOf hα hT hnot ⟨α - 1 + i + 1, by omega⟩) := by
  have hle : h + α ≤ μ.card := hcard.ge; let q := decreaseAlphaParam hα hT hnot
  have hq1 := one_le_decreaseAlphaParam hα hT hnot; have hqh := decreaseAlphaParam_le hα hT hnot
  obtain ⟨_, hstep⟩ := isRowIncreasing_iff.mp (mem_restrictedSYT.mp hT)
  dsimp only [decreaseAlphaPermOf]
  rcases lt_trichotomy (i + 1) (q - 1) with hlt | heq | hgt
  · rw [decreaseAlphaPerm_mk_eq _ (α + i), decreaseAlphaPerm_mk_eq _ (α + i + 1)]; exact hstep i hi
  · rw [decreaseAlphaPerm_mk_eq _ (α + (q - 2)), decreaseAlphaPerm_mk_eq _ (α - 1)]
    have hs := hstep (q - 2) (by omega)
    rw [rowIndex_mk_congr (α + (q - 2) + 1) (α - 1 + q)] at hs
    exact hs.trans_le (rowIndex_decreaseAlphaParam_le hα hT hnot)
  · rcases eq_or_lt_of_le (show q - 1 ≤ i by omega) with rfl | hgt'
    · rw [decreaseAlphaPerm_mk_eq _ (α - 1), decreaseAlphaPerm_mk_eq _ (α - 1 + (q + 1))]
      exact rowIndex_lt_of_decreaseAlphaParam_lt hα hT hnot (by omega) (by omega)
    · rw [decreaseAlphaPerm_mk_eq _ (α + i), decreaseAlphaPerm_mk_eq _ (α + i + 1)]
      exact hstep i hi
/-- Pairwise row-or-column strictness of `decreaseAlphaTableau` when `μ.card = h + α`. -/
theorem decreaseAlphaTableau_standard (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (x y : Fin μ.card) (hxy : x < y) :
    YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) x <
        YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) y ∨
      YoungTableau.colIndex (decreaseAlphaTableau hα T hT) x <
        YoungTableau.colIndex (decreaseAlphaTableau hα T hT) y := by
  by_cases hmem : T ∈ restrictedSYT μ h (α - 1)
  · simp only [decreaseAlphaTableau_of_mem hα hT hmem, ← rowIndex_def, ← colIndex_def]
    exact rowIndex_lt_or_colIndex_lt_of_lt T hxy
  · simp only [rowIndex_decreaseAlphaTableau_of_notMem hα hT hmem,
      colIndex_decreaseAlphaTableau_of_notMem hα hT hmem]
    have hle : h + α ≤ μ.card := hcard.ge; let q := decreaseAlphaParam hα hT hmem
    have hq1 := one_le_decreaseAlphaParam hα hT hmem; have hqh := decreaseAlphaParam_le hα hT hmem
    have hy_bound : y.val < h + α := hcard ▸ y.isLt; have hx_lt_y : x.val < y.val := hxy
    rcases eq_or_lt_of_le (show y.val ≤ h + α - 1 by omega) with hy_last | hy_lt
    · have hcorner := isCorner_cellOf_decreaseAlphaParam hh hα hcard hT hmem
      have hy_sigma : decreaseAlphaPermOf hα hT hmem y = ⟨α - 1 + q, by omega⟩ :=
        decreaseAlphaPerm_mk_eq y (α - 1 + q)
      rw [hy_sigma]; by_contra! hge
      have hsx_ne : decreaseAlphaPermOf hα hT hmem x ≠ ⟨α - 1 + q, by omega⟩ :=
        hy_sigma ▸ (decreaseAlphaPermOf hα hT hmem).injective.ne hxy.ne
      exact (cellOf_injective T).ne hsx_ne (hcorner.eq_of_le (cellOf_mem T _)
        (by rw [cellOf_eq_mk, cellOf_eq_mk]; exact Prod.mk_le_mk.mpr ⟨hge.1, hge.2⟩))
    · rcases lt_or_ge x.val (α - 1) with hx_small | hx_ge
      · rw [show decreaseAlphaPermOf hα hT hmem x = x by
          rw [decreaseAlphaPerm_apply]; split_ifs <;> first | rfl | omega]
        refine rowIndex_lt_or_colIndex_lt_of_lt T (Fin.lt_def.mpr ?_)
        rw [decreaseAlphaPerm_apply]; split_ifs; all_goals first | omega | (dsimp; omega)
      · refine Or.inl ?_
        rw [congrArg (fun z ↦ rowIndex T (decreaseAlphaPermOf hα hT hmem z))
            (show x = ⟨α - 1 + (x.val - (α - 1)), by omega⟩ from Fin.ext (by dsimp; omega)),
          congrArg (fun z ↦ rowIndex T (decreaseAlphaPermOf hα hT hmem z))
            (show y = ⟨α - 1 + (y.val - (α - 1)), by omega⟩ from Fin.ext (by dsimp; omega))]
        exact fin_lt_of_step (fun z ↦ rowIndex T (decreaseAlphaPermOf hα hT hmem z)) (by omega)
          (fun _ hk ↦ rowIndex_decreaseAlphaTableau_step hα hcard hT hmem hk) (by omega) (by omega)
/-- **The base-case $\alpha$-decreasing map $\varphi_{\mu, h, \alpha}$ at $|\mu| = h + \alpha$.** -/
def decreaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) : StandardYoungTableau μ :=
  ofTableau (decreaseAlphaTableau hα T hT) (decreaseAlphaTableau_standard hh hα hcard hT)
theorem decreaseAlphaBase_def (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) : decreaseAlphaBase hh hα hcard hT =
      ofTableau (decreaseAlphaTableau hα T hT) (decreaseAlphaTableau_standard hh hα hcard hT) :=
  (rfl)
@[scoped simp] theorem toTableau_decreaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h α) :
    (decreaseAlphaBase hh hα hcard hT).toTableau = decreaseAlphaTableau hα T hT := by
  rw [decreaseAlphaBase_def, ofTableau_toTableau]
@[simp, grind =] theorem rowIndex_decreaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h α) (m : Fin μ.card) :
    rowIndex (decreaseAlphaBase hh hα hcard hT) m =
      YoungTableau.rowIndex (decreaseAlphaTableau hα T hT) m := by
  rw [decreaseAlphaBase_def, rowIndex_ofTableau]
theorem decreaseAlphaBase_of_mem (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (hmem : T ∈ restrictedSYT μ h (α - 1)) :
    decreaseAlphaBase hh hα hcard hT = T := by
  ext c; rw [decreaseAlphaBase_def, ofTableau_apply, decreaseAlphaTableau_of_mem hα hT hmem,
    StandardYoungTableau.toTableau_apply]
/-- **$\varphi_{\mu, h, \alpha}$ maps $\mathrm{SYT}_{h, \alpha}(\mu)$ into
$\mathrm{SYT}_{h, \alpha - 1}(\mu)$ when $|\mu| = h + \alpha$.** -/
theorem decreaseAlphaBase_mem_restrictedSYT (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) :
    decreaseAlphaBase hh hα hcard hT ∈ restrictedSYT μ h (α - 1) := by
  by_cases hmem : T ∈ restrictedSYT μ h (α - 1)
  · rwa [decreaseAlphaBase_of_mem hh hα hcard hT hmem]
  · rw [mem_restrictedSYT, isRowIncreasing_iff_of_le (by omega)]; intro i hi
    simp only [rowIndex_decreaseAlphaBase, rowIndex_decreaseAlphaTableau_of_notMem hα hT hmem]
    exact rowIndex_decreaseAlphaTableau_step hα hcard hT hmem hi

private theorem rowIndex_increaseAlphaTableau_step (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) {i : ℕ} (hi : i + 1 < h) :
    rowIndex T (increaseAlphaPermOf hcard.ge hα hT hnot ⟨α + i, by omega⟩) <
      rowIndex T (increaseAlphaPermOf hcard.ge hα hT hnot ⟨α + i + 1, by omega⟩) := by
  have hle : h + α ≤ μ.card := hcard.ge
  let p := increaseAlphaParam hle hα hT hnot; have hp := increaseAlphaParam_lt hle hα hT hnot
  obtain ⟨_, hstep⟩ := isRowIncreasing_iff.mp (mem_restrictedSYT.mp hT)
  dsimp only [increaseAlphaPermOf]
  rcases lt_trichotomy (i + 1) p with hlt | heq | hgt
  · rw [increaseAlphaPerm_mk_eq _ (α - 1 + i), increaseAlphaPerm_mk_eq _ (α - 1 + i + 1)]
    exact hstep i hi
  · rw [increaseAlphaPerm_mk_eq _ (α - 1 + i), increaseAlphaPerm_mk_eq _ (h + α - 1)]
    exact rowIndex_lt_last_of_lt_increaseAlphaParam hle hα hT hnot (by omega)
  · rcases eq_or_lt_of_le (show p ≤ i by omega) with rfl | hgt'
    · rw [increaseAlphaPerm_mk_eq _ (h + α - 1), increaseAlphaPerm_mk_eq _ (α - 1 + p + 1)]
      exact (rowIndex_last_le_increaseAlphaParam hle hα hT hnot).trans_lt (hstep p hi)
    · rw [increaseAlphaPerm_mk_eq _ (α - 1 + i), increaseAlphaPerm_mk_eq _ (α - 1 + i + 1)]
      exact hstep i hi
private theorem colIndex_add_one_eq_rowLen_of_lt_increaseAlphaParam (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α)
    {j : ℕ} (hj : j < increaseAlphaParam hcard.ge hα hT hnot) :
    colIndex T ⟨α - 1 + j, by have := increaseAlphaParam_lt hcard.ge hα hT hnot; omega⟩ + 1 =
      μ.rowLen (rowIndex T ⟨α - 1 + j, by
        have := increaseAlphaParam_lt hcard.ge hα hT hnot; omega⟩) :=
  colIndex_add_one_eq_rowLen_of_forall_gt fun z hmz ↦ by
    have : z.val < h + α := hcard ▸ z.isLt; have : α - 1 + j < z.val := hmz
    rcases eq_or_lt_of_le (show z.val ≤ h + α - 1 by omega) with hz_last | hz_lt
    · rw [show z = ⟨h + α - 1, by omega⟩ from Fin.ext hz_last]
      exact rowIndex_lt_last_of_lt_increaseAlphaParam hcard.ge hα hT hnot hj
    · rw [show z = ⟨α - 1 + (z.val - (α - 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)
/-- Pairwise row-or-column strictness of `increaseAlphaTableau` when `μ.card = h + α`. -/
theorem increaseAlphaTableau_standard (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (x y : Fin μ.card) (hxy : x < y) :
    YoungTableau.rowIndex (increaseAlphaTableau hcard.ge hα T hT) x <
        YoungTableau.rowIndex (increaseAlphaTableau hcard.ge hα T hT) y ∨
      YoungTableau.colIndex (increaseAlphaTableau hcard.ge hα T hT) x <
        YoungTableau.colIndex (increaseAlphaTableau hcard.ge hα T hT) y := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hh) with rfl | hh2
  · have hmem : T ∈ restrictedSYT μ 1 α := restrictedSYT_one hcard.ge ▸ Finset.mem_univ T
    simp only [increaseAlphaTableau_of_mem hcard.ge hα hT hmem, ← rowIndex_def, ← colIndex_def]
    exact rowIndex_lt_or_colIndex_lt_of_lt T hxy
  · by_cases hmem : T ∈ restrictedSYT μ h α
    · simp only [increaseAlphaTableau_of_mem hcard.ge hα hT hmem, ← rowIndex_def, ← colIndex_def]
      exact rowIndex_lt_or_colIndex_lt_of_lt T hxy
    · simp only [rowIndex_increaseAlphaTableau_of_notMem hcard.ge hα hT hmem,
        colIndex_increaseAlphaTableau_of_notMem hcard.ge hα hT hmem]
      have hle : h + α ≤ μ.card := hcard.ge
      let p := increaseAlphaParam hle hα hT hmem; have hp := increaseAlphaParam_lt hle hα hT hmem
      have hy_bound : y.val < h + α := hcard ▸ y.isLt; have hx_lt_y : x.val < y.val := hxy
      rcases lt_trichotomy x.val (α - 1) with hx_small | hx_first | hx_ge
      · rw [show increaseAlphaPermOf hle hα hT hmem x = x by
          rw [increaseAlphaPerm_apply]; split_ifs <;> first | rfl | omega]
        refine rowIndex_lt_or_colIndex_lt_of_lt T (Fin.lt_def.mpr ?_)
        rw [increaseAlphaPerm_apply]; split_ifs; all_goals first | omega | (dsimp; omega)
      · rw [increaseAlphaPerm_mk_eq x (α - 1 + p)]
        rcases lt_trichotomy y.val (α + p) with hy_left | hy_mid | hy_right
        · refine Or.inr ?_; let j := y.val - α; have hj_lt_p : j < p := by omega
          rw [increaseAlphaPerm_mk_eq y (α - 1 + j)]
          have hr_j_lt := rowIndex_lt_last_of_lt_increaseAlphaParam hle hα hT hmem hj_lt_p
          have hr_last_le := rowIndex_last_le_increaseAlphaParam hle hα hT hmem
          have hc_p_lt_last : colIndex T ⟨α - 1 + p, by omega⟩ < colIndex T ⟨h + α - 1, by omega⟩ :=
            (rowIndex_lt_or_colIndex_lt_of_lt T (Fin.lt_def.mpr
              (show α - 1 + p < h + α - 1 by omega))).resolve_left hr_last_le.not_gt
          have := μ.rowLen_anti _ _ hr_j_lt.le; have := colIndex_lt_rowLen T ⟨h + α - 1, by omega⟩
          have := colIndex_add_one_eq_rowLen_of_lt_increaseAlphaParam hα hcard hT hmem hj_lt_p
          omega
        · rw [increaseAlphaPerm_mk_eq y (h + α - 1)]
          exact rowIndex_lt_or_colIndex_lt_of_lt T (Fin.lt_def.mpr (by dsimp; omega))
        · refine Or.inl ?_; rw [increaseAlphaPerm_mk_eq y (α - 1 + (y.val - α))]
          exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)
      · refine Or.inl ?_
        rw [congrArg (fun z ↦ rowIndex T (increaseAlphaPermOf hle hα hT hmem z))
            (show x = ⟨α + (x.val - α), by omega⟩ from Fin.ext (by dsimp; omega)),
          congrArg (fun z ↦ rowIndex T (increaseAlphaPermOf hle hα hT hmem z))
            (show y = ⟨α + (y.val - α), by omega⟩ from Fin.ext (by dsimp; omega))]
        exact fin_lt_of_step (fun z ↦ rowIndex T (increaseAlphaPermOf hle hα hT hmem z)) (by omega)
          (fun _ hk ↦ rowIndex_increaseAlphaTableau_step hα hcard hT hmem hk) (by omega) (by omega)
/-- **The base-case $\alpha$-increasing map $\phi_{\mu, h, \alpha}$ at $|\mu| = h + \alpha$.** -/
def increaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) : StandardYoungTableau μ :=
  ofTableau (increaseAlphaTableau hcard.ge hα T hT) (increaseAlphaTableau_standard hh hα hcard hT)
theorem increaseAlphaBase_def (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) : increaseAlphaBase hh hα hcard hT =
      ofTableau (increaseAlphaTableau hcard.ge hα T hT)
        (increaseAlphaTableau_standard hh hα hcard hT) := (rfl)
@[scoped simp] theorem toTableau_increaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h (α - 1)) :
    (increaseAlphaBase hh hα hcard hT).toTableau = increaseAlphaTableau hcard.ge hα T hT := by
  rw [increaseAlphaBase_def, ofTableau_toTableau]
@[simp, grind =] theorem rowIndex_increaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h (α - 1)) (m : Fin μ.card) :
    rowIndex (increaseAlphaBase hh hα hcard hT) m =
      YoungTableau.rowIndex (increaseAlphaTableau hcard.ge hα T hT) m := by
  rw [increaseAlphaBase_def, rowIndex_ofTableau]
theorem increaseAlphaBase_of_mem (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hmem : T ∈ restrictedSYT μ h α) :
    increaseAlphaBase hh hα hcard hT = T := by
  ext c; rw [increaseAlphaBase_def, ofTableau_apply, increaseAlphaTableau_of_mem hcard.ge hα hT
    hmem, StandardYoungTableau.toTableau_apply]
/-- **$\phi_{\mu, h, \alpha}$ maps $\mathrm{SYT}_{h, \alpha - 1}(\mu)$ into
$\mathrm{SYT}_{h, \alpha}(\mu)$ when $|\mu| = h + \alpha$.** -/
theorem increaseAlphaBase_mem_restrictedSYT (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) :
    increaseAlphaBase hh hα hcard hT ∈ restrictedSYT μ h α := by
  by_cases hmem : T ∈ restrictedSYT μ h α
  · rwa [increaseAlphaBase_of_mem hh hα hcard hT hmem]
  · rw [mem_restrictedSYT, isRowIncreasing_iff_of_le hcard.ge]; intro i hi
    simp only [rowIndex_increaseAlphaBase,
      rowIndex_increaseAlphaTableau_of_notMem hcard.ge hα hT hmem]
    exact rowIndex_increaseAlphaTableau_step hα hcard hT hmem hi

/-! ### Parameter Duality `p = q - 1`, Inverse Bijection, and `α`-Independence -/
/-- **Difference-set preservation under `decreaseAlphaBase`.** -/
theorem decreaseAlphaBase_notMem_restrictedSYT (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (hnot : T ∉ restrictedSYT μ h (α - 1)) :
    decreaseAlphaBase hh hα hcard hT ∉ restrictedSYT μ h α := by
  have hh2 := two_le_of_mem_restrictedSYT_of_notMem_pred hα hT hnot
  have hle : h + α ≤ μ.card := hcard.ge; let U := decreaseAlphaBase hh hα hcard hT
  have hU := decreaseAlphaBase_mem_restrictedSYT hh hα hcard hT
  let q := decreaseAlphaParam hα hT hnot
  have hq1 := one_le_decreaseAlphaParam hα hT hnot; have hqh := decreaseAlphaParam_le hα hT hnot
  rw [mem_restrictedSYT_iff_of_mem_restrictedSYT_pred hh2 hα hle hU, not_lt]
  have hle_mid : rowIndex U ⟨h + α - 1, by omega⟩ ≤ rowIndex U ⟨α - 1 + (q - 1), by omega⟩ := by
    simp only [U, rowIndex_decreaseAlphaBase, rowIndex_decreaseAlphaTableau_of_notMem hα hT hnot]
    rw [decreaseAlphaPerm_mk_eq _ (α - 1 + q), decreaseAlphaPerm_mk_eq _ (α - 1)]
    exact rowIndex_decreaseAlphaParam_le hα hT hnot
  rcases eq_or_lt_of_le hqh with hqeq | hlt
  · rwa [rowIndex_mk_congr (h + α - 2) (α - 1 + (q - 1))]
  · have hlt_end := (mem_restrictedSYT.mp hU).rowIndex_lt (i := q - 1) (j := h - 1)
      (by omega) (by omega)
    rw [rowIndex_mk_congr (α - 1 + (h - 1)) (h + α - 2)] at hlt_end; exact hle_mid.trans hlt_end.le
/-- **Parameter relation $p(\varphi(T)) = q(T) - 1$.** -/
theorem increaseAlphaParam_decreaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h α) (hnot : T ∉ restrictedSYT μ h (α - 1)) :
    increaseAlphaParam hcard.ge hα (decreaseAlphaBase_mem_restrictedSYT hh hα hcard hT)
        (decreaseAlphaBase_notMem_restrictedSYT hh hα hcard hT hnot) =
      decreaseAlphaParam hα hT hnot - 1 := by
  have hle : h + α ≤ μ.card := hcard.ge; let q := decreaseAlphaParam hα hT hnot
  have hq1 := one_le_decreaseAlphaParam hα hT hnot; have hqh := decreaseAlphaParam_le hα hT hnot
  refine (increaseAlphaParam_eq_iff hle hα _ _ (by omega)).mpr ⟨?_, fun i hi ↦ ?_⟩ <;>
    simp only [rowIndex_decreaseAlphaBase, rowIndex_decreaseAlphaTableau_of_notMem hα hT hnot]
  · rw [decreaseAlphaPerm_mk_eq _ (α - 1 + q), decreaseAlphaPerm_mk_eq _ (α - 1)]
    exact rowIndex_decreaseAlphaParam_le hα hT hnot
  · rw [decreaseAlphaPerm_mk_eq _ (α + i), decreaseAlphaPerm_mk_eq _ (α + (q - 1))]
    exact (mem_restrictedSYT.mp hT).rowIndex_lt hi (by omega)
/-- **Difference-set preservation under `increaseAlphaBase`.** -/
theorem increaseAlphaBase_notMem_restrictedSYT_pred (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    increaseAlphaBase hh hα hcard hT ∉ restrictedSYT μ h (α - 1) := by
  have hle : h + α ≤ μ.card := hcard.ge
  have hh2 := two_le_of_mem_restrictedSYT_pred_of_notMem hle hα hT hnot
  let V := increaseAlphaBase hh hα hcard hT
  have hV := increaseAlphaBase_mem_restrictedSYT hh hα hcard hT
  let p := increaseAlphaParam hle hα hT hnot; have hp := increaseAlphaParam_lt hle hα hT hnot
  rw [mem_restrictedSYT_pred_iff_of_mem_restrictedSYT hh2 hα hV, not_lt]
  have hle_mid : rowIndex V ⟨α + p, by omega⟩ ≤ rowIndex V ⟨α - 1, by omega⟩ := by
    simp only [V, rowIndex_increaseAlphaBase,
      rowIndex_increaseAlphaTableau_of_notMem hle hα hT hnot]
    rw [increaseAlphaPerm_mk_eq _ (h + α - 1), increaseAlphaPerm_mk_eq _ (α - 1 + p)]
    exact rowIndex_last_le_increaseAlphaParam hle hα hT hnot
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · rwa [rowIndex_mk_congr α (α + p)]
  · have hlt_start := (mem_restrictedSYT.mp hV).rowIndex_lt hp_pos hp
    rw [rowIndex_mk_congr (α + 0) α] at hlt_start; exact hlt_start.le.trans hle_mid
/-- **Parameter relation $q(\phi(T)) = p(T) + 1$.** -/
theorem decreaseAlphaParam_increaseAlphaBase (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (hT : T ∈ restrictedSYT μ h (α - 1)) (hnot : T ∉ restrictedSYT μ h α) :
    decreaseAlphaParam hα (increaseAlphaBase_mem_restrictedSYT hh hα hcard hT)
        (increaseAlphaBase_notMem_restrictedSYT_pred hh hα hcard hT hnot) =
      increaseAlphaParam hcard.ge hα hT hnot + 1 := by
  have hle : h + α ≤ μ.card := hcard.ge
  let p := increaseAlphaParam hle hα hT hnot; have hp := increaseAlphaParam_lt hle hα hT hnot
  refine (decreaseAlphaParam_eq_iff hα _ _ (by omega) (by omega)).mpr ⟨?_, fun i hi hgt ↦ ?_⟩ <;>
    simp only [rowIndex_increaseAlphaBase, rowIndex_increaseAlphaTableau_of_notMem hle hα hT hnot]
  · rw [increaseAlphaPerm_mk_eq _ (h + α - 1), increaseAlphaPerm_mk_eq _ (α - 1 + p)]
    exact rowIndex_last_le_increaseAlphaParam hle hα hT hnot
  · rw [increaseAlphaPerm_mk_eq _ (α - 1 + p), increaseAlphaPerm_mk_eq _ (α - 1 + (i - 1))]
    exact (mem_restrictedSYT.mp hT).rowIndex_lt (by omega) (by omega)

private theorem decreaseAlphaPerm_congr (hle : h + α ≤ μ.card) (hα : 0 < α) {q₁ q₂ : ℕ}
    (hq₁1 : 1 ≤ q₁) (hq₁h : q₁ ≤ h) (hq₂1 : 1 ≤ q₂) (hq₂h : q₂ ≤ h) (heq : q₁ = q₂) :
    decreaseAlphaPerm hle hα q₁ hq₁1 hq₁h = decreaseAlphaPerm hle hα q₂ hq₂1 hq₂h := by
  subst heq; rfl
private theorem increaseAlphaPerm_congr (hle : h + α ≤ μ.card) (hα : 0 < α) {p₁ p₂ : ℕ}
    (hp₁ : p₁ < h) (hp₂ : p₂ < h) (heq : p₁ = p₂) :
    increaseAlphaPerm hle hα p₁ hp₁ = increaseAlphaPerm hle hα p₂ hp₂ := by subst heq; rfl
/-- **Left inverse law $\phi_{\mu, h, \alpha}(\varphi_{\mu, h, \alpha}(T)) = T$.** -/
@[simp, grind =] theorem increaseAlphaBase_decreaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h α) :
    increaseAlphaBase hh hα hcard (decreaseAlphaBase_mem_restrictedSYT hh hα hcard hT) = T := by
  by_cases hmem : T ∈ restrictedSYT μ h (α - 1)
  · have hU_eq := decreaseAlphaBase_of_mem hh hα hcard hT hmem
    rw [increaseAlphaBase_of_mem hh hα hcard _ (hU_eq.symm ▸ hT), hU_eq]
  · have hU_not := decreaseAlphaBase_notMem_restrictedSYT hh hα hcard hT hmem
    have hq1 := one_le_decreaseAlphaParam hα hT hmem; have hqh := decreaseAlphaParam_le hα hT hmem
    have hperm : (increaseAlphaPermOf hcard.ge hα
          (decreaseAlphaBase_mem_restrictedSYT hh hα hcard hT) hU_not).symm =
        decreaseAlphaPermOf hα hT hmem := by
      dsimp only [increaseAlphaPermOf, decreaseAlphaPermOf]
      rw [increaseAlphaPerm_congr hcard.ge hα _ (by omega)
        (increaseAlphaParam_decreaseAlphaBase hh hα hcard hT hmem), ← decreaseAlphaPerm_symm,
        Equiv.symm_symm]
    ext c; rw [← StandardYoungTableau.toTableau_apply, ← StandardYoungTableau.toTableau_apply,
      toTableau_increaseAlphaBase, increaseAlphaTableau_of_notMem hcard.ge hα _ hU_not,
      toTableau_decreaseAlphaBase, decreaseAlphaTableau_of_notMem hα hT hmem, hperm,
      Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
/-- **Right inverse law $\varphi_{\mu, h, \alpha}(\phi_{\mu, h, \alpha}(T)) = T$.** -/
@[simp, grind =] theorem decreaseAlphaBase_increaseAlphaBase (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (hT : T ∈ restrictedSYT μ h (α - 1)) :
    decreaseAlphaBase hh hα hcard (increaseAlphaBase_mem_restrictedSYT hh hα hcard hT) = T := by
  by_cases hmem : T ∈ restrictedSYT μ h α
  · have hV_eq := increaseAlphaBase_of_mem hh hα hcard hT hmem
    rw [decreaseAlphaBase_of_mem hh hα hcard _ (hV_eq.symm ▸ hT), hV_eq]
  · have hV_not := increaseAlphaBase_notMem_restrictedSYT_pred hh hα hcard hT hmem
    have hp := increaseAlphaParam_lt hcard.ge hα hT hmem
    have hperm : (decreaseAlphaPermOf hα
          (increaseAlphaBase_mem_restrictedSYT hh hα hcard hT) hV_not).symm =
        increaseAlphaPermOf hcard.ge hα hT hmem := by
      dsimp only [decreaseAlphaPermOf, increaseAlphaPermOf]
      rw [decreaseAlphaPerm_congr hcard.ge hα _ _ (by omega) (by omega)
        (decreaseAlphaParam_increaseAlphaBase hh hα hcard hT hmem), ← increaseAlphaPerm_symm,
        Equiv.symm_symm]
    ext c; rw [← StandardYoungTableau.toTableau_apply, ← StandardYoungTableau.toTableau_apply,
      toTableau_decreaseAlphaBase, decreaseAlphaTableau_of_notMem hα _ hV_not,
      toTableau_increaseAlphaBase, increaseAlphaTableau_of_notMem hcard.ge hα hT hmem, hperm,
      Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
/-- **Base-case $\alpha$-shift bijection at $|\mu| = h + \alpha$.** -/
def alphaShiftBaseEquiv (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α) :
    {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α} ≃
      {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)} where
  toFun T := ⟨decreaseAlphaBase hh hα hcard T.2,
    decreaseAlphaBase_mem_restrictedSYT hh hα hcard T.2⟩
  invFun U := ⟨increaseAlphaBase hh hα hcard U.2,
    increaseAlphaBase_mem_restrictedSYT hh hα hcard U.2⟩
  left_inv T := Subtype.ext (increaseAlphaBase_decreaseAlphaBase hh hα hcard T.2)
  right_inv U := Subtype.ext (decreaseAlphaBase_increaseAlphaBase hh hα hcard U.2)
@[scoped simp] theorem alphaShiftBaseEquiv_apply_coe (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (S : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α}) :
    (alphaShiftBaseEquiv hh hα hcard S : StandardYoungTableau μ) =
      decreaseAlphaBase hh hα hcard S.2 := (rfl)
@[scoped simp] theorem alphaShiftBaseEquiv_symm_apply_coe (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (U : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)}) :
    ((alphaShiftBaseEquiv hh hα hcard).symm U : StandardYoungTableau μ) =
      increaseAlphaBase hh hα hcard U.2 := (rfl)
theorem alphaShiftBaseEquiv_apply_coe_of_mem (hh : 0 < h) (hα : 0 < α) (hcard : μ.card = h + α)
    (S : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h α})
    (hmem : S.1 ∈ restrictedSYT μ h (α - 1)) :
    (alphaShiftBaseEquiv hh hα hcard S : StandardYoungTableau μ) = S.1 :=
  decreaseAlphaBase_of_mem hh hα hcard S.2 hmem
theorem alphaShiftBaseEquiv_symm_apply_coe_of_mem (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) (U : {T : StandardYoungTableau μ // T ∈ restrictedSYT μ h (α - 1)})
    (hmem : U.1 ∈ restrictedSYT μ h α) :
    ((alphaShiftBaseEquiv hh hα hcard).symm U : StandardYoungTableau μ) = U.1 :=
  increaseAlphaBase_of_mem hh hα hcard U.2 hmem
/-- **Base-case equinumerosity $f_{h, \alpha}^\mu = f_{h, \alpha - 1}^\mu$ at
$|\mu| = h + \alpha$.** -/
theorem restrictedStandardCount_eq_pred_of_card_eq (hh : 0 < h) (hα : 0 < α)
    (hcard : μ.card = h + α) :
    restrictedStandardCount μ h α = restrictedStandardCount μ h (α - 1) := by
  classical
  rw [restrictedStandardCount_def, restrictedStandardCount_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (alphaShiftBaseEquiv hh hα hcard)
end BaseCaseBijections

/-! ### Independence of `restrictedStandardCount` from `α` -/
section AlphaIndependence
/-- **Stepwise $\alpha$-invariance $f_{h, \alpha}^\mu = f_{h, \alpha - 1}^\mu$ for all
$h + \alpha \le |\mu|$ and $\alpha > 0$.** -/
theorem restrictedStandardCount_eq_pred {μ : YoungDiagram} {h α : ℕ} (hα : 0 < α)
    (hle : h + α ≤ μ.card) :
    restrictedStandardCount μ h α = restrictedStandardCount μ h (α - 1) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [restrictedStandardCount_zero (by omega), restrictedStandardCount_zero (by omega)]
  · obtain ⟨d, hd⟩ : ∃ d, μ.card = h + α + d := ⟨μ.card - (h + α), by omega⟩
    induction d generalizing μ with
    | zero => exact restrictedStandardCount_eq_pred_of_card_eq hh hα (by omega)
    | succ d ih =>
      rw [restrictedStandardCount_eq_sum_corners (by omega),
        restrictedStandardCount_eq_sum_corners (by omega)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have := (YoungDiagram.mem_corners.mp hc).card_erase; exact ih (by omega) (by omega)
/-- **Reduction to $\alpha = 0$**: whenever `h + α ≤ μ.card`, $f_{h, \alpha}^\mu = f_{h, 0}^\mu$. -/
theorem restrictedStandardCount_eq_zero_right {μ : YoungDiagram} {h α : ℕ}
    (hle : h + α ≤ μ.card) : restrictedStandardCount μ h α = restrictedStandardCount μ h 0 := by
  induction α with
  | zero => rfl
  | succ α ih => rw [restrictedStandardCount_eq_pred (Nat.succ_pos α) hle]; exact ih (by omega)
/-- **Full $\alpha$-independence of $f_{h, \alpha}^\mu$.** For every Young diagram `μ` and all
`h, α, β` with `h + α ≤ μ.card` and `h + β ≤ μ.card`, $f_{h, \alpha}^\mu = f_{h, \beta}^\mu$. -/
theorem restrictedStandardCount_eq_of_add_le_card {μ : YoungDiagram} {h α β : ℕ}
    (hα : h + α ≤ μ.card) (hβ : h + β ≤ μ.card) :
    restrictedStandardCount μ h α = restrictedStandardCount μ h β :=
  (restrictedStandardCount_eq_zero_right hα).trans (restrictedStandardCount_eq_zero_right hβ).symm
/-- Partition-indexed form of $\alpha$-independence: for every partition `ν ⊢ k` and all `h, α, β`
with `h + α ≤ k` and `h + β ≤ k`, $f_{h, \alpha}^\nu = f_{h, \beta}^\nu$. -/
theorem restrictedStandardCount_ofPartition_eq_of_add_le {k : ℕ} (ν : k.Partition)
    {h α β : ℕ} (hα : h + α ≤ k) (hβ : h + β ≤ k) :
    restrictedStandardCount (YoungDiagram.ofPartition ν) h α =
      restrictedStandardCount (YoungDiagram.ofPartition ν) h β :=
  restrictedStandardCount_eq_of_add_le_card
    (by simpa only [YoungDiagram.card_ofPartition] using hα)
    (by simpa only [YoungDiagram.card_ofPartition] using hβ)
end AlphaIndependence
end Papers.arxiv_2410_16758

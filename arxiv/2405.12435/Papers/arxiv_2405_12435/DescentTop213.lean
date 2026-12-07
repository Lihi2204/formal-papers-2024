module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12435.DescentTop212

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Descent-Top Decomposition and Generating Function for Catalan Words Avoiding `21-3`

This module formalizes the `21-3` descent-top analysis of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`), proved under standard
Lean axioms on top of the shared descent-top and series infrastructure in `DescentTop212`:

- **Last-letter refinement, recurrence, and functional equation for `21-3`**
  (`catalanAvoid21_213_last`, `v213`, `avoidsVincular21_213_iff_le`,
  `avoidsVincular21_213_iff_descentTopsWithLast`, `v213_one_one`, `v213_one_right`, `v213_sub_le`,
  `v213_rec_nat`, `v213_rec_int`, `v213Bivar`, `v213Bivar_func_eq`).
- **Kernel root, explicit convergent generating function, and formal `ℚ⟦X⟧` formula**
  (`x213`, `k213`, `c21_213_real_gf_eq`, `x213Series`, `catalanAvoid21Series_213_eq`).
- **Source discrepancy counterexample** (`errata_21_3thm_denom_counterexample`).

## Main declarations

- `Papers.arxiv_2405_12435.catalanAvoid21_213_last`, `v213`, `v213_sub_le`, `v213_rec_int`
- `Papers.arxiv_2405_12435.v213Bivar`, `v213Bivar_func_eq`, `x213`, `k213`
- `Papers.arxiv_2405_12435.c21_213_real_gf_eq`, `x213Series`, `catalanAvoid21Series_213_eq`
- `Papers.arxiv_2405_12435.errata_21_3thm_denom_counterexample`

## Source correspondence

- `main.tex`, descent-top `21-3` subsection: last-letter recurrence
  (`\label{21-3lem1}`, `\eqref{21-3lem1e1}`), bivariate functional equation (`\label{21-3lem2}`,
  `\eqref{21-3lem2e1}`), and explicit generating function (`\label{21-3thm}`, `\eqref{21-3thme1}`).

## Formalization Notes

In `main.tex`, `\label{21-3thm}` prints `2t(1 - 3x + t^2)` instead
of `2t(1 - 3t + t^2)` in the denominator of `x(t)`. Clearing denominators in `k(t; x) = 0` gives
`t(1 - 3t + t^2) x^2 - (1 - 3t + 2t^2 - t^3) x + (1 - t)(1 - 2t) = 0`, whose denominator in the
quadratic formula is `2t(1 - 3t + t^2)`. At `t = 1 / 32`, the printed self-referential equation
with denominator `2t(1 - 3x + t^2)` admits no real solution `x_val`, and evaluating one step of
the printed denominator at `x213 t` yields `x_bad < 0` with `k(t; x_bad) ≠ 0` and makes the
right-hand side of `\eqref{21-3thme1}` strictly negative while `∑_{n ≥ 1} c_n(21-3) t^n > 0`; see
`errata_21_3thm_denom_counterexample`.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology


/-- Subset `V_{n,a}` of `21-3`-avoiding Catalan words of length `n` with final letter `a`. -/
def catalanAvoid21_213_last (n a : ℕ) : Finset (List ℕ) :=
  (catalanAvoid21 2 1 3 n).filter fun w ↦ w.getLast? = some a

theorem catalanAvoid21_213_last_def (n a : ℕ) :
    catalanAvoid21_213_last n a =
      (catalanAvoid21 2 1 3 n).filter fun w ↦ w.getLast? = some a := by
  unfold catalanAvoid21_213_last; rfl

@[simp, grind =] theorem mem_catalanAvoid21_213_last_iff {n a : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21_213_last n a ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular21 2 1 3 w ∧ w.getLast? = some a := by
  simp [catalanAvoid21_213_last_def, and_assoc]

/-- Number `v_n(a) = |V_{n,a}|` of `21-3`-avoiding Catalan words of length `n` ending in `a`. -/
def v213 (n a : ℕ) : ℕ := (catalanAvoid21_213_last n a).card

theorem v213_def (n a : ℕ) : v213 n a = (catalanAvoid21_213_last n a).card := by
  unfold v213; rfl

/-- Support condition: `v_n(a) = 0` unless `1 ≤ n ∧ 1 ≤ a ∧ a ≤ n`. -/
theorem v213_eq_zero_of_outside {n a : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ a ∧ a ≤ n)) : v213 n a = 0 := by
  rw [v213_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; obtain ⟨hlen, hcat, _, hlast⟩ := mem_catalanAvoid21_213_last_iff.mp hw
  have hne : w ≠ [] := by rintro rfl; simp at hlast
  have ha_eq : w.getLast hne = a := Option.some.inj (List.getLast?_eq_some_getLast hne ▸ hlast)
  have ha_mem := mem_Icc_of_isCatalanWord hcat (ha_eq ▸ List.getLast_mem hne)
  have hn1 : 1 ≤ n := by have := List.length_pos_iff.mpr hne; omega
  exact h ⟨hn1, ha_mem.1, hlen ▸ ha_mem.2⟩

@[simp] theorem v213_zero_left (a : ℕ) : v213 0 a = 0 := v213_eq_zero_of_outside (by omega)
@[simp] theorem v213_zero_right (n : ℕ) : v213 n 0 = 0 := v213_eq_zero_of_outside (by omega)
theorem v213_eq_zero_of_lt {n a : ℕ} (h : n < a) : v213 n a = 0 :=
  v213_eq_zero_of_outside (by omega)

/-- Partition of `c_n(21-3)` by final letter `a ∈ {1, …, n}` for `n ≥ 1`. -/
theorem c21_213_eq_sum_v213 {n : ℕ} (hn : 1 ≤ n) :
    c21 2 1 3 n = ∑ a ∈ Finset.Icc 1 n, v213 n a := by
  change (catalanAvoid21 2 1 3 n).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.getLast?.getD 0) (t := Finset.Icc 1 n)
    fun w hw ↦ by
      obtain ⟨hlen, hcat, _⟩ := mem_catalanAvoid21_iff.mp (Finset.mem_coe.mp hw)
      have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
      dsimp only; rw [Finset.mem_coe, List.getLast?_eq_some_getLast hne, Option.getD_some]
      have hm := mem_Icc_of_isCatalanWord hcat (List.getLast_mem hne)
      exact Finset.mem_Icc.mpr ⟨hm.1, hlen ▸ hm.2⟩]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [v213_def, catalanAvoid21_213_last_def]; congr 1; ext w
  simp only [Finset.mem_filter, mem_catalanAvoid21_iff]
  refine ⟨fun ⟨⟨hl, hc, ha⟩, hd⟩ ↦ ?_, fun ⟨⟨hl, hc, ha⟩, hlast⟩ ↦ ?_⟩
  · have hne : w ≠ [] := by rintro rfl; simp at hl; omega
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some] at hd
    exact ⟨⟨hl, hc, ha⟩, hd ▸ List.getLast?_eq_some_getLast hne⟩
  · rw [hlast, Option.getD_some]; exact ⟨⟨hl, hc, ha⟩, rfl⟩

private lemma isTripleOrderIso_213_iff {x y z : ℕ} :
    IsTripleOrderIso x y z 2 1 3 ↔ y < x ∧ x < z :=
  ⟨fun ⟨_, h10, h02, _, _, _⟩ ↦ by omega,
    fun ⟨_, _⟩ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- Avoiding `21-3` is equivalent to every entry right of a descent `w[i] > w[i + 1]` satisfying
`w[k] ≤ w[i]`. -/
theorem avoidsVincular21_213_iff_le {w : List ℕ} :
    AvoidsVincular21 2 1 3 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          w[k]'hk ≤ w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) := by
  constructor
  · intro hav i k hik hk hd; by_contra hgt; push Not at hgt
    exact hav ⟨i, k, hik, hk, isTripleOrderIso_213_iff.mpr ⟨hd, hgt⟩⟩
  · rintro hall ⟨i, k, hik, hk, hiso⟩
    obtain ⟨hd, hxz⟩ := isTripleOrderIso_213_iff.mp hiso
    have := hall i k hik hk hd; omega

/-- Subsequence characterization: `w` avoids `21-3` iff `descentTopsWithLast w` is weakly
decreasing (`Pairwise (· ≥ ·)`). -/
theorem avoidsVincular21_213_iff_descentTopsWithLast {w : List ℕ} :
    AvoidsVincular21 2 1 3 w ↔ (descentTopsWithLast w).Pairwise (· ≥ ·) :=
  avoidsVincular21_213_iff_le.trans
    (post_descent_rel_iff_pairwise_descentTopsWithLast (· ≥ ·) (fun h ↦ h.le)
      fun h1 h2 ↦ by omega)

@[simp] theorem v213_one_one : v213 1 1 = 1 := by decide

/-- First-column recurrence: for `n ≥ 2`, `v_n(1) = ∑_{j=1}^{n-1} v_{n-1}(j)`. -/
theorem v213_one_right {n : ℕ} (hn : 2 ≤ n) :
    v213 n 1 = ∑ j ∈ Finset.Icc 1 (n - 1), v213 (n - 1) j := by
  rw [← c21_213_eq_sum_v213 (by omega), v213_def]
  change _ = (catalanAvoid21 2 1 3 (n - 1)).card
  refine (Finset.card_bij (fun u _ ↦ u ++ [1]) ?_ (fun _ _ _ _ h ↦ List.append_inj_left' h rfl)
    ?_).symm
  · intro u hu
    obtain ⟨hul, huc, hua⟩ := mem_catalanAvoid21_iff.mp hu
    have hu_ne : u ≠ [] := by intro h; simp [h] at hul; omega
    have hlast_pos := (mem_Icc_of_isCatalanWord huc (List.getLast_mem hu_ne)).1
    have hcat1 := (isCatalanWord_concat_iff hu_ne 1).mpr ⟨huc, le_refl 1, by omega⟩
    have hav1 : AvoidsVincular21 2 1 3 (u ++ [1]) := by
      rw [avoidsVincular21_213_iff_descentTopsWithLast]
      have hua' := avoidsVincular21_213_iff_descentTopsWithLast.mp hua
      have hw_ne : u ++ [1] ≠ [] := by simp
      have hgl1 : (u ++ [1]).getLast hw_ne = 1 := by simp
      rw [descentTopsWithLast_eq_append_getLast hw_ne, hgl1, descentTops_concat hu_ne 1]
      rcases eq_or_lt_of_le hlast_pos with heq | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        simpa [← heq, descentTopsWithLast_eq_append_getLast hu_ne] using hua'
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
          ← descentTopsWithLast_eq_append_getLast hu_ne, List.pairwise_append]
        refine ⟨hua', by simp, fun z hz y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]
        have := (mem_Icc_of_isCatalanWord huc (mem_of_mem_descentTopsWithLast hz)).1
        exact ge_iff_le.mpr this
    exact mem_catalanAvoid21_213_last_iff.mpr ⟨by simp [hul]; omega, hcat1, hav1, by simp⟩
  · intro w hw
    obtain ⟨hlen, hcat, hav, hlast⟩ := mem_catalanAvoid21_213_last_iff.mp hw
    have hw_ne : w ≠ [] := by intro h; simp [h] at hlen; omega
    have h1_eq : w.getLast hw_ne = 1 :=
      Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
    set u := w.dropLast
    have hsplit : u ++ [1] = w := h1_eq ▸ List.dropLast_append_getLast hw_ne
    have hu_len : u.length = n - 1 := by simp [u, hlen]
    have hu_ne : u ≠ [] := by intro h; simp [h] at hu_len; omega
    rw [← hsplit] at hcat hav
    exact ⟨u, mem_catalanAvoid21_iff.mpr
      ⟨hu_len, (isCatalanWord_concat_iff hu_ne 1).mp hcat |>.1, avoidsVincular21_prefix hav⟩,
      hsplit⟩

/-- Additive form of the `21-3` recurrence (`n ≥ 2`, `2 ≤ a ≤ n`), together with the combinatorial
subtraction bound `≤ v_{n-1}(a - 1)`. -/
theorem v213_add_subSum_eq {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    let subSum := ∑ j ∈ Finset.Icc 2 (a - 1),
      ∑ m ∈ Finset.Icc (j + 1) (n - a + 1), Nat.choose (m - 2) (j - 1) * v213 (n - m) (a - 1)
    subSum ≤ v213 (n - 1) (a - 1) ∧
      v213 n a + subSum = ∑ j ∈ Finset.Icc (a - 1) (n - 1), v213 (n - 1) j := by
  intro subSum
  let S := (catalanAvoid21_213_last (n - 1) (a - 1)).filter fun τ ↦
    ∃ hne : descentTops τ ≠ [], (descentTops τ).getLast hne = a - 1
  have hS_card : S.card = subSum := by
    have hdecomp := card_rightmostDescentTop_decomp (P := AvoidsVincular21 2 1 3)
      (L := n - 1) (c := a - 1) (d := a - 1) (by omega) (by omega)
      (fun _ hav ↦ avoidsVincular21_prefix hav)
      (fun hα_ne _ hα_av hα_last _ hdtl_eq ↦ by
        rw [avoidsVincular21_213_iff_descentTopsWithLast, hdtl_eq, List.pairwise_append]
        have hα_p := avoidsVincular21_213_iff_descentTopsWithLast.mp hα_av
        refine ⟨hα_p, by simp, fun z hz y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]
        rw [descentTopsWithLast_eq_append_getLast hα_ne, hα_last] at hz hα_p
        rcases List.mem_append.mp hz with hz' | hz_last
        · exact (List.pairwise_append.mp hα_p).2.2 z hz' (a - 1) (by simp)
        · rw [List.mem_singleton.mp hz_last])
    dsimp only at hdecomp
    have heq_S : (((catalanWords (n - 1)).filter (AvoidsVincular21 2 1 3)).filter
        fun w ↦ w.getLast? = some (a - 1)) = catalanAvoid21_213_last (n - 1) (a - 1) := rfl
    rw [heq_S, show n - 1 + 1 - (a - 1) = n - a + 1 by omega] at hdecomp
    rw [hdecomp]
    refine Finset.sum_bij (fun b _ ↦ a - b) (fun b hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by rw [Finset.mem_Icc] at hb₁ hb₂; omega)
      (fun j hj ↦ ⟨a - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩) fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rw [show a - 1 + 2 - b = (a - b) + 1 by omega, show a - 1 - b = a - b - 1 by omega]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show n - 1 + 1 - m = n - m by omega]; rfl
  have hpart := card_snoc_partition_sub (P := AvoidsVincular21 2 1 3) hn ha2 han
    avoidsVincular21_prefix S (Finset.filter_subset _ _)
    (fun {ρ b} hρ hb_lo hb_hi ↦ by
      have hρ' : ρ ∈ catalanAvoid21_213_last (n - 1) b := hρ
      obtain ⟨_, hρ_cat, hρ_av, hρ_last⟩ := mem_catalanAvoid21_213_last_iff.mp hρ'
      have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρ_last
      have hρ_lval : ρ.getLast hρ_ne = b :=
        Option.some.inj ((List.getLast?_eq_some_getLast hρ_ne).symm.trans hρ_last)
      have hw_ne : ρ ++ [a] ≠ [] := by simp
      have hgl_a : (ρ ++ [a]).getLast hw_ne = a := by simp
      have hρ_p := avoidsVincular21_213_iff_descentTopsWithLast.mp hρ_av
      rw [avoidsVincular21_213_iff_descentTopsWithLast,
        descentTopsWithLast_eq_append_getLast hw_ne, hgl_a,
        descentTops_concat hρ_ne a, hρ_lval]
      rcases eq_or_lt_of_le hb_lo with rfl | hb_gt
      · simp only [show ¬ (a < a - 1) by omega, ↓reduceIte, forall_const, S, Finset.mem_filter,
          hρ', true_and, not_exists]
        rw [descentTopsWithLast_eq_append_getLast hρ_ne, hρ_lval, List.pairwise_append] at hρ_p
        rw [List.pairwise_append]
        refine ⟨fun ⟨_, _, hge⟩ hne hlast ↦ ?_, fun hno ↦ ⟨hρ_p.1, by simp, fun z hz y hy ↦ ?_⟩⟩
        · have : a - 1 ≥ a := hge (a - 1) (hlast ▸ List.getLast_mem hne) a (by simp); omega
        · rw [List.mem_singleton.mp hy]
          have hdt_ne : descentTops ρ ≠ [] := List.ne_nil_of_mem hz
          have hz_ge_last : (descentTops ρ).getLast hdt_ne ≤ z := by
            rw [List.getLast_eq_getElem]
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
            · simp [heq]
            · exact List.pairwise_iff_getElem.mp hρ_p.1 _ _ hidx (by omega) hlt
          have hlast_ge : (descentTops ρ).getLast hdt_ne ≥ a - 1 :=
            hρ_p.2.2 _ (List.getLast_mem hdt_ne) (a - 1) (by simp)
          have hne_a1 := hno hdt_ne
          exact ge_iff_le.mpr (by omega)
      · simp only [show b ≠ a - 1 by omega, IsEmpty.forall_iff, iff_true]
        rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hb_gt_a
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
          simpa [← hρ_lval, descentTopsWithLast_eq_append_getLast hρ_ne] using hρ_p
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hb_gt_a).elim, ← hρ_lval,
            ← descentTopsWithLast_eq_append_getLast hρ_ne, List.pairwise_append]
          refine ⟨hρ_p, by simp, fun z hz y hy ↦ ?_⟩
          rw [List.mem_singleton.mp hy]
          rw [descentTopsWithLast_eq_append_getLast hρ_ne, hρ_lval] at hz hρ_p
          rcases List.mem_append.mp hz with hz' | hzb
          · have : z ≥ b := (List.pairwise_append.mp hρ_p).2.2 z hz' b (by simp)
            exact ge_iff_le.mpr (by omega)
          · rw [List.mem_singleton.mp hzb]; exact ge_iff_le.mpr hb_gt_a.le)
  dsimp only at hpart; rwa [← hS_card]

/-- Subtraction bound for `v_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem v213_sub_le {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    ∑ j ∈ Finset.Icc 2 (a - 1),
        ∑ m ∈ Finset.Icc (j + 1) (n - a + 1), Nat.choose (m - 2) (j - 1) * v213 (n - m) (a - 1) ≤
      v213 (n - 1) (a - 1) :=
  (v213_add_subSum_eq hn ha2 han).1

/-- Exact `ℕ` recurrence for `v_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem v213_rec_nat {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    v213 n a =
      (∑ j ∈ Finset.Icc (a - 1) (n - 1), v213 (n - 1) j) -
        ∑ j ∈ Finset.Icc 2 (a - 1),
          ∑ m ∈ Finset.Icc (j + 1) (n - a + 1),
            Nat.choose (m - 2) (j - 1) * v213 (n - m) (a - 1) := by
  have h := (v213_add_subSum_eq hn ha2 han).2; omega

/-- Exact `ℤ` recurrence for `v_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem v213_rec_int {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    (v213 n a : ℤ) =
      (∑ j ∈ Finset.Icc (a - 1) (n - 1), (v213 (n - 1) j : ℤ)) -
        ∑ j ∈ Finset.Icc 2 (a - 1),
          ∑ m ∈ Finset.Icc (j + 1) (n - a + 1),
            (Nat.choose (m - 2) (j - 1) : ℤ) * (v213 (n - m) (a - 1) : ℤ) := by
  have hz : (v213 n a : ℤ) + ∑ j ∈ Finset.Icc 2 (a - 1),
      ∑ m ∈ Finset.Icc (j + 1) (n - a + 1),
        (Nat.choose (m - 2) (j - 1) : ℤ) * (v213 (n - m) (a - 1) : ℤ) =
      ∑ j ∈ Finset.Icc (a - 1) (n - 1), (v213 (n - 1) j : ℤ) := by
    exact_mod_cast (v213_add_subSum_eq hn ha2 han).2
  linarith

/-- Bivariate generating function `v(t; x) = ∑_{n ≥ 1} (∑_{a=1}^n v_n(a) x^{a-1}) t^n`. -/
noncomputable def v213Bivar (t x : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), (v213 (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)

theorem v213Bivar_def (t x : ℝ) :
    v213Bivar t x =
      ∑' n : ℕ,
        (∑ a ∈ Finset.Icc 1 (n + 1), (v213 (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1) := by
  unfold v213Bivar; rfl

theorem v213Bivar_eq_bivarGF (t x : ℝ) : v213Bivar t x = bivarGF v213 t x := by
  rw [v213Bivar_def, bivarGF_def]

/-- Absolute convergence of `v213Bivar t x` on `|t| < 1 / 16`, `|x| ≤ 3 / 2`. -/
theorem summable_v213Bivar {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) :
    Summable (fun n : ℕ ↦
      ‖(∑ a ∈ Finset.Icc 1 (n + 1), (v213 (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)‖) ∧
      |v213Bivar t x| ≤ ∑' n : ℕ, (6 * |t|) ^ (n + 1) := by
  rw [v213Bivar_eq_bivarGF]
  exact summable_bivarGF (fun {n} hn ↦ by rw [← c21_213_eq_sum_v213 hn]; exact c21_le_four_pow ..)
    ht hx

/-- Specializing `x = 1` in `v213Bivar` recovers the ordinary generating function of
`c_n(21-3)`. -/
theorem v213Bivar_one_eq_evalAt {t : ℝ} (ht : |t| < 1 / 16) :
    v213Bivar t 1 = evalAt (catalanAvoid21Series ℚ 2 1 3) t := by
  rw [v213Bivar_def, ← (hasSum_catalanAvoid21Series_real 2 1 3 (by linarith)).tsum_eq]
  congr 1; ext n; simp [← Nat.cast_sum, ← c21_213_eq_sum_v213 (by omega : 1 ≤ n + 1)]

/-- Functional equation for `v(t; x)` on `|t| < 1 / 16`, `|x| ≤ 3 / 2`, `x ≠ 1`. -/
theorem v213Bivar_func_eq {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) (hx1 : x ≠ 1) :
    (1 + x ^ 2 * t / (1 - x) + x * t ^ 3 / ((1 - t) * (1 - 2 * t))) * v213Bivar t x =
      t + t / (1 - x) * v213Bivar t 1 +
        x * t ^ 3 / ((1 - t) * (1 - 2 * t)) * v213Bivar t (x * t / (1 - t)) := by
  have hfe := bivar_func_eq_of_rec (f := v213) (δ := 1) (le_refl 1)
    (fun h ↦ v213_eq_zero_of_lt h)
    (fun {n} hn ↦ by rw [← c21_213_eq_sum_v213 hn]; exact c21_le_four_pow ..)
    v213_one_one (fun hn ↦ v213_one_right hn) (fun hn ha2 han ↦ v213_rec_int hn ha2 han)
    ht hx hx1
  dsimp only at hfe
  rw [← v213Bivar_eq_bivarGF, ← v213Bivar_eq_bivarGF, ← v213Bivar_eq_bivarGF] at hfe
  have ht1 : 1 - t ≠ 0 := by have := abs_lt.mp ht; linarith
  have ht2 : 1 - 2 * t ≠ 0 := by have := abs_lt.mp ht; linarith
  have hβ : x ^ 1 * (t / (1 - t)) ^ 1 * (t ^ 2 / (1 - 2 * t)) =
      x * t ^ 3 / ((1 - t) * (1 - 2 * t)) := by
    field_simp [ht1, ht2]
  rwa [hβ] at hfe

/-- Kernel root `x(t)` for the `21-3` functional equation. -/
noncomputable def x213 (t : ℝ) : ℝ :=
  (1 - 3 * t + 2 * t ^ 2 - t ^ 3 -
      Real.sqrt
        (1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 - 12 * t ^ 5 + t ^ 6)) /
    (2 * t * (1 - 3 * t + t ^ 2))

theorem x213_def (t : ℝ) :
    x213 t =
      (1 - 3 * t + 2 * t ^ 2 - t ^ 3 -
          Real.sqrt
            (1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 - 12 * t ^ 5 + t ^ 6)) /
        (2 * t * (1 - 3 * t + t ^ 2)) := by
  unfold x213; rfl

/-- Kernel factor `k(t; x) = 1 + x^2 t / (1 - x) + x t^3 / ((1 - t)(1 - 2t))` for `21-3`. -/
noncomputable def k213 (t x : ℝ) : ℝ :=
  1 + x ^ 2 * t / (1 - x) + x * t ^ 3 / ((1 - t) * (1 - 2 * t))

theorem k213_def (t x : ℝ) :
    k213 t x = 1 + x ^ 2 * t / (1 - x) + x * t ^ 3 / ((1 - t) * (1 - 2 * t)) := by
  unfold k213; rfl

private lemma x213_eq_rat {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    x213 t = (1 - 2 * t) / (1 - 3 * t + t ^ 2) := by
  have ht3 : t ^ 3 < t ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hpos : 0 < 1 - 5 * t + 6 * t ^ 2 - t ^ 3 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hsq : 1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 - 12 * t ^ 5 + t ^ 6 =
      (1 - 5 * t + 6 * t ^ 2 - t ^ 3) ^ 2 := by ring
  rw [x213_def, hsq, Real.sqrt_sq hpos.le,
    show 1 - 3 * t + 2 * t ^ 2 - t ^ 3 - (1 - 5 * t + 6 * t ^ 2 - t ^ 3) =
      (2 * t) * (1 - 2 * t) by ring,
    show 2 * t * (1 - 3 * t + t ^ 2) = (2 * t) * (1 - 3 * t + t ^ 2) by rfl]
  exact mul_div_mul_left _ _ (mul_ne_zero two_ne_zero ht.1.ne')

private lemma x213_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    1 < x213 t ∧ x213 t < 5 / 4 ∧ 1 - x213 t < 0 ∧ x213 t * t / (1 - t) < 1 / 12 := by
  have hden : 0 < 1 - 3 * t + t ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hx1 : 1 < x213 t := by
    rw [x213_eq_rat ht, one_lt_div hden]; nlinarith [ht.1, ht.2]
  have hx54 : x213 t < 5 / 4 := by
    rw [x213_eq_rat ht, div_lt_div_iff₀ hden (by norm_num)]; nlinarith [ht.1, ht.2, sq_nonneg t]
  have hm : x213 t * t / (1 - t) < 1 / 12 := by
    rw [div_lt_iff₀ (by linarith [ht.2])]; nlinarith [ht.1, ht.2, hx54]
  exact ⟨hx1, hx54, by linarith, hm⟩

private lemma k213_x213_eq_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    k213 t (x213 t) = 0 := by
  have h1t : 1 - t ≠ 0 := by linarith [ht.1, ht.2]
  have h2t : 1 - 2 * t ≠ 0 := by linarith [ht.1, ht.2]
  have hden : 1 - 3 * t + t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have h1x : 1 - (1 - 2 * t) / (1 - 3 * t + t ^ 2) = (-t * (1 - t)) / (1 - 3 * t + t ^ 2) := by
    rw [one_sub_div hden]; ring
  have h1x_ne : (-t * (1 - t)) / (1 - 3 * t + t ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht.1.ne') h1t) hden
  have ha : ((1 - 2 * t) / (1 - 3 * t + t ^ 2)) ^ 2 * t /
      (1 - (1 - 2 * t) / (1 - 3 * t + t ^ 2)) =
      -(1 - 2 * t) ^ 2 / ((1 - t) * (1 - 3 * t + t ^ 2)) := by
    rw [h1x, div_eq_iff h1x_ne]; field_simp [hden, h1t, ht.1.ne']
  have hb : (1 - 2 * t) / (1 - 3 * t + t ^ 2) * t ^ 3 / ((1 - t) * (1 - 2 * t)) =
      t ^ 3 / ((1 - t) * (1 - 3 * t + t ^ 2)) := by
    field_simp [hden, h1t, h2t]
  have hprod : (1 - t) * (1 - 3 * t + t ^ 2) ≠ 0 := mul_ne_zero h1t hden
  apply mul_left_cancel₀ hprod
  rw [k213_def, x213_eq_rat ht, ha, hb, mul_add, mul_add,
    mul_div_cancel₀ _ hprod, mul_div_cancel₀ _ hprod, mul_zero]
  ring

private lemma k213_iter_ge_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ k213 t (x213 t * (t / (1 - t)) ^ i) := by
  have ht0 := ht.1; have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have hx0 : 0 ≤ x213 t := by linarith [(x213_bounds ht).1]
  have hq : (t / (1 - t)) ^ i ≤ t / (1 - t) :=
    pow_le_of_le_one (div_nonneg ht0.le h1t.le) ((div_lt_one h1t).mpr (by linarith)).le (by omega)
  have hxi_nn : 0 ≤ x213 t * (t / (1 - t)) ^ i := mul_nonneg hx0 (by positivity)
  have hxi_lt1 : x213 t * (t / (1 - t)) ^ i < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hq hx0
    have h2 : x213 t * (t / (1 - t)) < 1 / 12 := by
      rw [← mul_div_assoc]; exact (x213_bounds ht).2.2.2
    linarith
  rw [k213_def]
  have hp1 : 0 ≤ (x213 t * (t / (1 - t)) ^ i) ^ 2 * t / (1 - x213 t * (t / (1 - t)) ^ i) :=
    div_nonneg (mul_nonneg (sq_nonneg _) ht0.le) (by linarith)
  have hp2 : 0 ≤ x213 t * (t / (1 - t)) ^ i * t ^ 3 / ((1 - t) * (1 - 2 * t)) :=
    div_nonneg (mul_nonneg hxi_nn (pow_nonneg ht0.le 3)) (mul_pos h1t h2t).le
  linarith

private lemma prod_B_213 {t x : ℝ} (h1t : 1 - t ≠ 0) (h2t : 1 - 2 * t ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (x * (t / (1 - t)) ^ (i + 1) * t ^ 3 / ((1 - t) * (1 - 2 * t)))) =
      x ^ j * t ^ (Nat.choose j 2 + 4 * j) /
        ((1 - t) ^ (Nat.choose j 2 + 2 * j) * (1 - 2 * t) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    have hc : Nat.choose (j + 1) 2 = Nat.choose j 2 + j := by
      cases j with | zero => simp | succ j =>
        rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm]
    have h1tj : (1 - t) ^ (Nat.choose j 2 + 2 * j) ≠ 0 := pow_ne_zero _ h1t
    have h2tj : (1 - 2 * t) ^ j ≠ 0 := pow_ne_zero _ h2t
    have h1tc : (1 - t) ^ (Nat.choose (j + 1) 2 + 2 * (j + 1)) ≠ 0 := pow_ne_zero _ h1t
    have h2tc : (1 - 2 * t) ^ (j + 1) ≠ 0 := pow_ne_zero _ h2t
    have h1tp : (1 - t) ^ (j + 1) ≠ 0 := pow_ne_zero _ h1t
    rw [div_pow, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), hc]
    rw [show Nat.choose j 2 + j + 4 * (j + 1) = (Nat.choose j 2 + 4 * j) + (j + 1 + 3) by omega,
      show Nat.choose j 2 + j + 2 * (j + 1) = (Nat.choose j 2 + 2 * j) + (j + 1 + 1) by omega,
      pow_succ x j, pow_add t (Nat.choose j 2 + 4 * j) (j + 1 + 3), pow_add t (j + 1) 3,
      pow_add (1 - t) (Nat.choose j 2 + 2 * j) (j + 1 + 1), pow_succ (1 - t) (j + 1),
      pow_succ (1 - 2 * t) j]
    field_simp [h1tp]

/-- Convergent real generating function for `21-3`-avoiding Catalan words on
`t ∈ Set.Ioo (0 : ℝ) (1 / 16)`. -/
theorem c21_213_real_gf_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    let numTerm : ℕ → ℝ := fun j ↦
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213 t ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i))
    let denTerm : ℕ → ℝ := fun j ↦
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213 t ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
          ((1 - t) ^ (j + 1) - x213 t * t ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i))
    Summable numTerm ∧ Summable denTerm ∧ (1 + (1 - x213 t) * ∑' j : ℕ, denTerm j) ≠ 0 ∧
      (∑' n : ℕ, (c21 2 1 3 (n + 1) : ℝ) * t ^ (n + 1)) =
        ((x213 t - 1) * (1 + ∑' j : ℕ, numTerm j)) /
          (1 + (1 - x213 t) * ∑' j : ℕ, denTerm j) := by
  intro numTerm denTerm
  have ht0 := ht.1; have ht_abs : |t| < 1 / 16 := by rw [abs_of_pos ht0]; exact ht.2
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have hx_lt54 : x213 t < 5 / 4 := (x213_bounds ht).2.1
  have hx1_lt : x213 t * (t / (1 - t)) < 1 / 12 := by
    rw [← mul_div_assoc]; exact (x213_bounds ht).2.2.2
  have hx0 : 0 ≤ x213 t := by linarith [(x213_bounds ht).1]
  have hxi_le1 : ∀ j, x213 t * (t / (1 - t)) ^ (j + 1) ≤ x213 t * (t / (1 - t)) := fun j ↦
    mul_le_mul_of_nonneg_left (pow_le_of_le_one (div_nonneg ht0.le h1t.le)
      ((div_lt_one h1t).mpr (by linarith [ht.2])).le (Nat.succ_ne_zero j)) hx0
  have hxi_bd : ∀ j, |x213 t * (t / (1 - t)) ^ (j + 1)| ≤ 3 / 2 := fun j ↦ by
    rw [abs_of_nonneg (mul_nonneg hx0 (pow_nonneg (div_nonneg ht0.le h1t.le) _))]
    linarith [hxi_le1 j, hx1_lt]
  have hxi_ne : ∀ j, x213 t * (t / (1 - t)) ^ (j + 1) ≠ 1 := fun j ↦ by linarith [hxi_le1 j, hx1_lt]
  let F : ℕ → ℝ := fun j ↦ v213Bivar t (x213 t * (t / (1 - t)) ^ (j + 1))
  let K : ℕ → ℝ := fun j ↦ k213 t (x213 t * (t / (1 - t)) ^ (j + 1))
  let A : ℕ → ℝ := fun j ↦ t + t / (1 - x213 t * (t / (1 - t)) ^ (j + 1)) * v213Bivar t 1
  let B : ℕ → ℝ := fun j ↦ x213 t * (t / (1 - t)) ^ (j + 1) * t ^ 3 / ((1 - t) * (1 - 2 * t))
  have hstep : ∀ j, K j * F j = A j + B j * F (j + 1) := fun j ↦ by
    have hmul : x213 t * (t / (1 - t)) ^ (j + 1) * t / (1 - t) =
        x213 t * (t / (1 - t)) ^ (j + 2) := by rw [pow_succ]; ring
    simpa only [F, K, A, B, k213_def, hmul] using v213Bivar_func_eq ht_abs (hxi_bd j) (hxi_ne j)
  have hB_bd : ∀ j, |B j| ≤ 1 / 2 := fun j ↦ by
    have hB_nn : 0 ≤ B j := div_nonneg (mul_nonneg (mul_nonneg hx0 (by positivity))
      (pow_nonneg ht0.le 3)) (mul_pos h1t h2t).le
    rw [abs_of_nonneg hB_nn]
    have ht3 : t ^ 3 / ((1 - t) * (1 - 2 * t)) ≤ 1 := by
      have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
      have ht3' : t ^ 3 ≤ t ^ 2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      rw [div_le_one (mul_pos h1t h2t)]; nlinarith [ht.1, ht.2, ht2, ht3']
    have h1 := mul_le_mul (hxi_le1 j) ht3 (by positivity) (by positivity)
    dsimp only [B]; rw [mul_div_assoc]; exact h1.trans (by linarith [hx1_lt])
  have hIter := hasSum_iterated_linear_eq (K := K) (A := A) (B := B) (F := F)
    (C_F := ∑' n : ℕ, (6 * |t|) ^ (n + 1)) (r := 1 / 2) (by norm_num) (by norm_num)
    hstep (fun j ↦ k213_iter_ge_one ht (by omega)) hB_bd
    (fun j ↦ (summable_v213Bivar ht_abs (hxi_bd j)).2)
  have hprod_k : ∀ j, ∏ i ∈ Finset.range j, K i =
      ∏ i ∈ Finset.Icc 1 j, k213 t (x213 t * (t / (1 - t)) ^ i) := fun j ↦
    Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; simp; omega) (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩) fun _ _ ↦ rfl
  have hprod_ins : ∀ j, ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i) =
      K j * ∏ i ∈ Finset.Icc 1 j, k213 t (x213 t * (t / (1 - t)) ^ i) := fun j ↦ by
    rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext; simp; omega,
      Finset.prod_insert (by simp)]
  have hc_rel : ∀ j, (Nat.choose (j + 1) 2 = Nat.choose j 2 + j) ∧
      (Nat.choose (j + 2) 2 = Nat.choose (j + 1) 2 + (j + 1)) := fun j ↦
    ⟨by cases j with | zero => simp | succ j =>
        rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm],
      by rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm]⟩
  have hterm_eq : ∀ j, (x213 t * t ^ 2 / ((1 - t) * (1 - 2 * t))) *
      (A j / K j * ∏ i ∈ Finset.range j, (B i / K i)) = numTerm j + v213Bivar t 1 * denTerm j :=
    fun j ↦ by
      rw [Finset.prod_div_distrib, hprod_k j, prod_B_213 h1t.ne' h2t.ne' j]
      have hKj : K j ≠ 0 := by linarith [k213_iter_ge_one ht (i := j + 1) (by omega)]
      have hpj : ∏ i ∈ Finset.Icc 1 j, k213 t (x213 t * (t / (1 - t)) ^ i) ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (Finset.one_le_prod₀ fun i hi ↦
          k213_iter_ge_one ht (Finset.mem_Icc.mp hi).1)).ne'
      have h1x_ne : 1 - x213 t * (t / (1 - t)) ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (hxi_ne j).symm
      have hsub_ne : (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) ≠ 0 := by
        have : (1 - t) ^ (j + 1) * (1 - x213 t * (t / (1 - t)) ^ (j + 1)) =
            (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) := by
          rw [mul_sub, mul_one, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ h1t.ne')]
        rw [← this]; exact mul_ne_zero (pow_ne_zero _ h1t.ne') h1x_ne
      have h1xj : 1 - x213 t * (t / (1 - t)) ^ (j + 1) =
          ((1 - t) ^ (j + 1) - x213 t * t ^ (j + 1)) / (1 - t) ^ (j + 1) := by
        rw [div_pow]; field_simp [pow_ne_zero (j + 1) h1t.ne']
      obtain ⟨hc1, hc2⟩ := hc_rel j
      have ht_exp : Nat.choose (j + 1) 2 + 3 * (j + 1) = Nat.choose j 2 + 4 * j + 3 := by omega
      have h1t_exp1 : Nat.choose (j + 2) 2 = Nat.choose j 2 + 2 * j + 1 := by omega
      dsimp only [A, numTerm, denTerm]; rw [hprod_ins j, h1xj, ht_exp, h1t_exp1, hc1]
      have h1t_c : (1 - t) ^ (Nat.choose j 2 + j) * (1 - t) ^ (j + 1) =
          (1 - t) ^ (Nat.choose j 2 + 2 * j + 1) := by rw [← pow_add]; congr 1; omega
      rw [show (1 - t) ^ (Nat.choose j 2 + j) =
          (1 - t) ^ (Nat.choose j 2 + 2 * j + 1) / (1 - t) ^ (j + 1) from
          eq_div_of_mul_eq (pow_ne_zero _ h1t.ne') h1t_c,
        show (1 - t) ^ (Nat.choose j 2 + 2 * j + 1) =
          (1 - t) ^ (Nat.choose j 2 + 2 * j) * (1 - t) by rw [pow_succ],
        show t ^ (Nat.choose j 2 + 4 * j + 3) = t ^ (Nat.choose j 2 + 4 * j) * t ^ 3 by
          rw [← pow_add],
        show (1 - 2 * t) ^ (j + 1) = (1 - 2 * t) ^ j * (1 - 2 * t) by rw [pow_succ],
        pow_succ (x213 t) j]
      field_simp [h1t.ne', h2t.ne', hKj, hpj, hsub_ne]
  have hp_ge : ∀ j, 1 ≤ ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i) := fun j ↦
    Finset.one_le_prod₀ fun i hi ↦ k213_iter_ge_one ht (Finset.mem_Icc.mp hi).1
  have hnum_le : ∀ j, 0 ≤ numTerm j ∧ numTerm j ≤ (1 / 128 : ℝ) ^ (j + 1) := fun j ↦ by
    have hpk := hp_ge j
    have hnn : 0 ≤ numTerm j := by dsimp only [numTerm]; positivity
    have hfac : t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) / (1 - t) ^ Nat.choose (j + 2) 2 ≤
        t ^ (2 * (j + 1)) := by
      have h2 := (hc_rel j).2
      rw [show Nat.choose (j + 1) 2 + 3 * (j + 1) = 2 * (j + 1) + Nat.choose (j + 2) 2 by omega,
        pow_add, mul_div_assoc, ← div_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (div_nonneg ht0.le h1t.le) ((div_lt_one h1t).mpr (by linarith [ht.2])).le)
    have hbase : t ^ 2 * x213 t / (1 - 2 * t) ≤ 1 / 128 := by
      rw [div_le_iff₀ h2t]; nlinarith [ht.1, ht.2, hx_lt54]
    have hpow_bd : t ^ (2 * (j + 1)) * x213 t ^ (j + 1) / (1 - 2 * t) ^ (j + 1) ≤
        (1 / 128 : ℝ) ^ (j + 1) := by
      rw [pow_mul, ← mul_pow, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hbase (j + 1)
    refine ⟨hnn, ?_⟩
    calc numTerm j
        ≤ t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213 t ^ (j + 1) /
            ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) * 1) := by
          dsimp only [numTerm]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hpk (by positivity))
      _ = (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) / (1 - t) ^ Nat.choose (j + 2) 2) *
            x213 t ^ (j + 1) / (1 - 2 * t) ^ (j + 1) := by
          rw [mul_one, div_mul_eq_mul_div, div_div]
      _ ≤ t ^ (2 * (j + 1)) * x213 t ^ (j + 1) / (1 - 2 * t) ^ (j + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
      _ ≤ (1 / 128 : ℝ) ^ (j + 1) := hpow_bd
  have hden_le : ∀ j, 0 ≤ denTerm j ∧ denTerm j ≤ (12 / 11 : ℝ) * numTerm j := fun j ↦ by
    have h1xi : 11 / 12 ≤ 1 - x213 t * (t / (1 - t)) ^ (j + 1) := by linarith [hxi_le1 j, hx1_lt]
    have hsub_ge : (11 / 12 : ℝ) * (1 - t) ^ (j + 1) ≤
        (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) := by
      have heq : (1 - t) ^ (j + 1) * (1 - x213 t * (t / (1 - t)) ^ (j + 1)) =
          (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) := by
        rw [mul_sub, mul_one, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ h1t.ne')]
      rw [← heq, mul_comm (11 / 12 : ℝ)]
      exact mul_le_mul_of_nonneg_left h1xi (by positivity)
    have hpk := hp_ge j
    have hsub_pos : 0 < (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) :=
      lt_of_lt_of_le (by positivity) hsub_ge
    refine ⟨by dsimp only [denTerm]; positivity, ?_⟩
    dsimp only [denTerm, numTerm]; rw [← mul_div_assoc, (hc_rel j).2]
    have hden_cmp : (1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
        ((11 / 12 : ℝ) * (1 - t) ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i) ≤
        (1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
          ((1 - t) ^ (j + 1) - x213 t * t ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_ge (by positivity)) (by positivity)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_cmp).trans_eq ?_
    rw [pow_add (1 - t) (Nat.choose (j + 1) 2) (j + 1)]
    field_simp [h1t.ne', h2t.ne', (lt_of_lt_of_le zero_lt_one hpk).ne']
  have hgeom : Summable fun j : ℕ ↦ (1 / 128 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hnum_sum : Summable numTerm := Summable.of_nonneg_of_le (fun j ↦ (hnum_le j).1)
    (fun j ↦ (hnum_le j).2) hgeom
  have hden_sum : Summable denTerm := Summable.of_nonneg_of_le (fun j ↦ (hden_le j).1)
    (fun j ↦ (hden_le j).2.trans (mul_le_mul_of_nonneg_left (hnum_le j).2 (by norm_num)))
    (hgeom.mul_left (12 / 11))
  have hF0_eq : (x213 t * t ^ 2 / ((1 - t) * (1 - 2 * t))) * v213Bivar t (x213 t * t / (1 - t)) =
      ∑' j : ℕ, numTerm j + v213Bivar t 1 * ∑' j : ℕ, denTerm j := by
    have hF0 : F 0 = v213Bivar t (x213 t * t / (1 - t)) := by simp [F, pow_one, mul_div_assoc]
    have hmul := hIter.mul_left (x213 t * t ^ 2 / ((1 - t) * (1 - 2 * t)))
    simp_rw [hterm_eq] at hmul
    rw [← hF0]
    exact hmul.unique (hnum_sum.hasSum.add (hden_sum.hasSum.mul_left _))
  have hv0 := v213Bivar_func_eq ht_abs (by
    rw [abs_of_pos (by linarith [(x213_bounds ht).1])]; linarith [hx_lt54])
    (x213_bounds ht).1.ne'
  rw [show 1 + x213 t ^ 2 * t / (1 - x213 t) + x213 t * t ^ 3 / ((1 - t) * (1 - 2 * t)) =
      k213 t (x213 t) from rfl, k213_x213_eq_zero ht, zero_mul] at hv0
  have h1x_ne : 1 - x213 t ≠ 0 := (x213_bounds ht).2.2.1.ne
  have hv1_eq : v213Bivar t 1 = (x213 t - 1) +
      (x213 t - 1) * (x213 t * t ^ 2 / ((1 - t) * (1 - 2 * t))) *
        v213Bivar t (x213 t * t / (1 - t)) := by
    have h0 := congr_arg ((1 - x213 t) / t * ·) hv0.symm; rw [mul_zero] at h0
    have h1 : (1 - x213 t) / t * (t + t / (1 - x213 t) * v213Bivar t 1 +
        x213 t * t ^ 3 / ((1 - t) * (1 - 2 * t)) * v213Bivar t (x213 t * t / (1 - t))) =
        (1 - x213 t) + v213Bivar t 1 -
          (x213 t - 1) * (x213 t * t ^ 2 / ((1 - t) * (1 - 2 * t))) *
            v213Bivar t (x213 t * t / (1 - t)) := by
      field_simp [ht0.ne', h1x_ne, h1t.ne', h2t.ne']; ring
    linarith [h0, h1]
  have hcoeff_pos : 0 < 1 + (1 - x213 t) * ∑' j : ℕ, denTerm j := by
    have htsum_le : ∑' j : ℕ, denTerm j ≤ 1 / 100 := by
      have hg : ∑' j : ℕ, (1 / 128 : ℝ) ^ (j + 1) = 1 / 127 := by
        have hrew : (fun j : ℕ ↦ (1 / 128 : ℝ) ^ (j + 1)) =
            fun j ↦ (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ j := by ext j; rw [pow_succ']
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      exact (hden_sum.tsum_le_tsum (fun j ↦ (hden_le j).2.trans
        (mul_le_mul_of_nonneg_left (hnum_le j).2 (by norm_num)))
        (hgeom.mul_left (12 / 11))).trans (by rw [tsum_mul_left, hg]; norm_num)
    have h1x_bd : -(1 / 4 : ℝ) < 1 - x213 t := by linarith [hx_lt54]
    have hdn : 0 ≤ ∑' j : ℕ, denTerm j := tsum_nonneg fun j ↦ (hden_le j).1
    nlinarith
  have hlin : (1 + (1 - x213 t) * ∑' j : ℕ, denTerm j) * v213Bivar t 1 =
      (x213 t - 1) * (1 + ∑' j : ℕ, numTerm j) := by
    linear_combination hv1_eq + (x213 t - 1) * hF0_eq
  refine ⟨hnum_sum, hden_sum, hcoeff_pos.ne', ?_⟩
  rw [(hasSum_catalanAvoid21Series_real 2 1 3
    (by rw [abs_of_pos ht.1]; linarith [ht.2])).tsum_eq,
    ← v213Bivar_one_eq_evalAt ht_abs]
  exact eq_div_of_mul_eq hcoeff_pos.ne' (by linarith)

/-- Formal power-series kernel root `x(t) ∈ ℚ⟦X⟧` for `21-3`. -/
noncomputable def x213Series : ℚ⟦X⟧ :=
  (1 - 2 * PowerSeries.X) * Ring.inverse (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2)

theorem x213Series_def :
    x213Series =
      (1 - 2 * PowerSeries.X) * Ring.inverse (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) := by
  unfold x213Series; rfl

/-- Formal quadratic-formula identity matching `x213Series` with `PowerSeries.posSqrt`. -/
theorem x213Series_eq :
    2 * PowerSeries.X * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * x213Series =
      1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 -
        PowerSeries.posSqrt (1 - 10 * PowerSeries.X + 37 * PowerSeries.X ^ 2 -
          62 * PowerSeries.X ^ 3 + 46 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6) := by
  have hsq : (1 - 5 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : ℚ⟦X⟧) ^ 2 =
      1 - 10 * PowerSeries.X + 37 * PowerSeries.X ^ 2 - 62 * PowerSeries.X ^ 3 +
        46 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by ring
  have hu : IsUnit (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv := Ring.mul_inverse_cancel _ hu
  rw [← hsq, PowerSeries.posSqrt_sq_self (by simp), x213Series_def]
  linear_combination 2 * PowerSeries.X * (1 - 2 * PowerSeries.X) * hinv

/-- Formal `ℚ⟦X⟧` generating function for `21-3`-avoiding Catalan words. -/
theorem catalanAvoid21Series_213_eq :
    let kSeries : ℕ → ℚ⟦X⟧ := fun i ↦
      1 + x213Series ^ 2 * PowerSeries.X ^ (2 * i + 1) *
          Ring.inverse ((1 - PowerSeries.X) ^ i *
            ((1 - PowerSeries.X) ^ i - x213Series * PowerSeries.X ^ i)) +
        x213Series * PowerSeries.X ^ (i + 3) *
          Ring.inverse ((1 - PowerSeries.X) ^ (i + 1) * (1 - 2 * PowerSeries.X))
    let numTerm : ℕ → ℚ⟦X⟧ := fun j ↦
      PowerSeries.X ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213Series ^ (j + 1) *
        Ring.inverse ((1 - PowerSeries.X) ^ Nat.choose (j + 2) 2 *
          (1 - 2 * PowerSeries.X) ^ (j + 1) * ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)
    let denTerm : ℕ → ℚ⟦X⟧ := fun j ↦
      PowerSeries.X ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213Series ^ (j + 1) *
        Ring.inverse ((1 - PowerSeries.X) ^ Nat.choose (j + 1) 2 *
          (1 - 2 * PowerSeries.X) ^ (j + 1) *
          ((1 - PowerSeries.X) ^ (j + 1) - x213Series * PowerSeries.X ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)
    Summable numTerm ∧ Summable denTerm ∧
      IsUnit (1 + (1 - x213Series) * ∑' j : ℕ, denTerm j) ∧
      catalanAvoid21Series ℚ 2 1 3 =
        ((x213Series - 1) * (1 + ∑' j : ℕ, numTerm j)) *
          Ring.inverse (1 + (1 - x213Series) * ∑' j : ℕ, denTerm j) := by
  intro kSeries numTerm denTerm
  let s₀ : ℝ := 1 / 64; have hs₀ : 0 < s₀ := by norm_num [s₀]
  let P : ℚ⟦X⟧ := 1 - PowerSeries.X
  have h1X_abs : AbsSummableAt P s₀ := (absSummableAt_one s₀).sub (absSummableAt_X s₀)
  have h12X_abs := absSummableAt_one_sub_two_X s₀
  have h12X_inv := inv_one_sub_half_bd (W := 2 * PowerSeries.X) (s := s₀) (by simp)
    (by rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2]
        exact (absSummableAt_C 2 s₀).mul (absSummableAt_X s₀))
    ((seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])).trans (by norm_num))
  have h1X_inv := inv_one_sub_half_bd (W := PowerSeries.X) (s := s₀) (by simp)
    (absSummableAt_X s₀) (by simp [s₀]; norm_num)
  have h1X_unit : IsUnit P := h1X_inv.1
  have h12X_unit : IsUnit (1 - 2 * PowerSeries.X : ℚ⟦X⟧) := h12X_inv.1
  let Q : ℚ⟦X⟧ := PowerSeries.X * Ring.inverse P
  have hQi : ∀ k, P ^ k * Q ^ k = PowerSeries.X ^ k := fun k ↦ by
    rw [← mul_pow]; dsimp only [Q]; rw [mul_left_comm, Ring.mul_inverse_cancel _ h1X_unit, mul_one]
  have hX_invP : ∀ k, PowerSeries.X ^ k * Ring.inverse (P ^ k) = Q ^ k := fun k ↦ by
    rw [inverse_pow_of_isUnit h1X_unit, ← mul_pow]
  have hQ_abs : AbsSummableAt Q s₀ := (absSummableAt_X s₀).mul h1X_inv.2.1
  have hQ_norm : seriesNorm Q s₀ ≤ 1 / 32 :=
    (absNorm_mul (a := 1 / 64) (b := 2) (by norm_num) ⟨absSummableAt_X s₀, by simp [s₀]⟩
      ⟨h1X_inv.2.1, h1X_inv.2.2⟩).2.trans (by norm_num)
  have hQ_cc : PowerSeries.constantCoeff Q = 0 := by simp [Q]
  have h3X_abs : AbsSummableAt (3 * PowerSeries.X - PowerSeries.X ^ 2) s₀ := by
    rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 3]
    exact ((absSummableAt_C 3 s₀).mul (absSummableAt_X s₀)).sub (absSummableAt_X_pow 2 s₀)
  have h3X_norm : seriesNorm (3 * PowerSeries.X - PowerSeries.X ^ 2) s₀ ≤ 1 / 2 := by
    rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 3]
    refine (seriesNorm_sub_le ((absSummableAt_C 3 s₀).mul (absSummableAt_X s₀))
      (absSummableAt_X_pow 2 s₀)).trans ?_
    have h1 := seriesNorm_mul_le (absSummableAt_C 3 s₀) (absSummableAt_X s₀)
    simp only [seriesNorm_C, seriesNorm_X, seriesNorm_X_pow, s₀] at h1 ⊢; norm_num at h1 ⊢
    linarith
  have hdenQ_inv := inv_one_sub_half_bd (W := 3 * PowerSeries.X - PowerSeries.X ^ 2) (s := s₀)
    (by simp) h3X_abs h3X_norm
  have hdenQ_eq : (1 - (3 * PowerSeries.X - PowerSeries.X ^ 2) : ℚ⟦X⟧) =
      1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
  rw [hdenQ_eq] at hdenQ_inv
  have hx_bd : AbsSummableAt x213Series s₀ ∧ seriesNorm x213Series s₀ ≤ 5 / 2 := by
    have hn12 : seriesNorm (1 - 2 * PowerSeries.X) s₀ ≤ 33 / 32 := by
      rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2]
      exact (seriesNorm_sub_le (absSummableAt_one s₀)
        ((absSummableAt_C 2 s₀).mul (absSummableAt_X s₀))).trans (by
          have h1 := seriesNorm_mul_le (absSummableAt_C 2 s₀) (absSummableAt_X s₀)
          simp only [seriesNorm_C, seriesNorm_X, seriesNorm_one, s₀] at h1 ⊢; norm_num at h1 ⊢
          linarith)
    have h := absNorm_mul (a := 33 / 32) (b := 2) (by norm_num) ⟨h12X_abs, hn12⟩
      ⟨hdenQ_inv.2.1, hdenQ_inv.2.2⟩
    rw [← x213Series_def] at h
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  have hxQ_bd : ∀ i, 1 ≤ i → IsUnit (1 - x213Series * Q ^ i) ∧
      AbsSummableAt (Ring.inverse (1 - x213Series * Q ^ i)) s₀ ∧
      seriesNorm (Ring.inverse (1 - x213Series * Q ^ i)) s₀ ≤ 2 := fun i hi ↦ by
    have hpow : seriesNorm (Q ^ i) s₀ ≤ 1 / 32 := (seriesNorm_pow_le hQ_abs i).trans
      ((pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm i).trans
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)))
    have hmul := absNorm_mul (a := 5 / 2) (b := 1 / 32) (by norm_num) hx_bd ⟨hQ_abs.pow i, hpow⟩
    exact inv_one_sub_half_bd (by simp [hQ_cc]; omega) hmul.1 (hmul.2.trans (by norm_num))
  have hk_rew : ∀ i, 1 ≤ i → kSeries i = 1 - (-(x213Series ^ 2 * PowerSeries.X * Q ^ (2 * i) *
      Ring.inverse (1 - x213Series * Q ^ i) +
      x213Series * PowerSeries.X ^ 2 * Q ^ (i + 1) * Ring.inverse (1 - 2 * PowerSeries.X))) :=
    fun i hi ↦ by
      have hfac1 : P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i) =
          P ^ (2 * i) * (1 - x213Series * Q ^ i) := by
        rw [two_mul, pow_add, mul_sub, mul_sub, mul_one]
        have h : P ^ i * P ^ i * (x213Series * Q ^ i) =
            P ^ i * (x213Series * (P ^ i * Q ^ i)) := by ring
        rw [h, hQi i]
      have hunit1 : IsUnit (1 - x213Series * Q ^ i) := (hxQ_bd i hi).1
      have ht1 : PowerSeries.X ^ (2 * i + 1) *
          Ring.inverse (P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i)) =
          PowerSeries.X * Q ^ (2 * i) * Ring.inverse (1 - x213Series * Q ^ i) := by
        rw [hfac1, inverse_mul_of_isUnit (h1X_unit.pow (2 * i)) hunit1, pow_succ]
        linear_combination
          PowerSeries.X * Ring.inverse (1 - x213Series * Q ^ i) * hX_invP (2 * i)
      have ht2 : PowerSeries.X ^ (i + 3) * Ring.inverse (P ^ (i + 1) * (1 - 2 * PowerSeries.X)) =
          PowerSeries.X ^ 2 * Q ^ (i + 1) * Ring.inverse (1 - 2 * PowerSeries.X) := by
        rw [inverse_mul_of_isUnit (h1X_unit.pow (i + 1)) h12X_unit,
          show i + 3 = (i + 1) + 2 by omega, pow_add PowerSeries.X]
        linear_combination
          PowerSeries.X ^ 2 * Ring.inverse (1 - 2 * PowerSeries.X) * hX_invP (i + 1)
      dsimp only [kSeries]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl,
        mul_assoc (x213Series ^ 2), ht1, mul_assoc x213Series, ht2]; ring
  have hk_bd : ∀ i, 1 ≤ i → IsUnit (kSeries i) ∧ AbsSummableAt (Ring.inverse (kSeries i)) s₀ ∧
      seriesNorm (Ring.inverse (kSeries i)) s₀ ≤ 2 := fun i hi ↦ by
    have hQ2i : seriesNorm (Q ^ (2 * i)) s₀ ≤ 1 := (seriesNorm_pow_le hQ_abs (2 * i)).trans
      ((pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm (2 * i)).trans
        (pow_le_one₀ (by norm_num) (by norm_num)))
    have hQi1 : seriesNorm (Q ^ (i + 1)) s₀ ≤ 1 := (seriesNorm_pow_le hQ_abs (i + 1)).trans
      ((pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm (i + 1)).trans
        (pow_le_one₀ (by norm_num) (by norm_num)))
    have hx2 := absNorm_mul (a := 5 / 2) (b := 5 / 2) (by norm_num) hx_bd hx_bd
    rw [← sq] at hx2
    have hA := absNorm_mul (a := 25 / 4 * (1 / 64) * 1) (b := 2) (by positivity)
      (absNorm_mul (a := 25 / 4 * (1 / 64)) (b := 1) (by positivity)
        (absNorm_mul (a := 25 / 4) (b := 1 / 64) (by norm_num)
          ⟨hx2.1, hx2.2.trans (by norm_num)⟩ ⟨absSummableAt_X s₀, by simp [s₀]⟩)
        ⟨hQ_abs.pow (2 * i), hQ2i⟩)
      ⟨(hxQ_bd i hi).2.1, (hxQ_bd i hi).2.2⟩
    have hB := absNorm_mul (a := 5 / 2 * (1 / 64) ^ 2 * 1) (b := 2) (by positivity)
      (absNorm_mul (a := 5 / 2 * (1 / 64) ^ 2) (b := 1) (by positivity)
        (absNorm_mul (a := 5 / 2) (b := (1 / 64) ^ 2) (by norm_num) hx_bd
          ⟨absSummableAt_X_pow 2 s₀, by simp [s₀]⟩)
        ⟨hQ_abs.pow (i + 1), hQi1⟩)
      ⟨h12X_inv.2.1, h12X_inv.2.2⟩
    have hW_abs := (hA.1.add hB.1).neg
    have hW_norm : seriesNorm (-(x213Series ^ 2 * PowerSeries.X * Q ^ (2 * i) *
        Ring.inverse (1 - x213Series * Q ^ i) +
        x213Series * PowerSeries.X ^ 2 * Q ^ (i + 1) * Ring.inverse (1 - 2 * PowerSeries.X))) s₀ ≤
        1 / 2 := by
      rw [seriesNorm_neg]
      exact (seriesNorm_add_le hA.1 hB.1).trans (by linarith [hA.2, hB.2])
    rw [hk_rew i hi]
    exact inv_one_sub_half_bd (by simp) hW_abs hW_norm
  have hc_rel : ∀ j, Nat.choose (j + 2) 2 = Nat.choose (j + 1) 2 + (j + 1) := fun j ↦ by
    rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm]
  have hk_prod_bd : ∀ j, IsUnit (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) ∧
      AbsSummableAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)) s₀ ∧
      seriesNorm (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)) s₀ ≤ 2 ^ (j + 1) :=
    fun j ↦ by
      obtain ⟨hu, hinv⟩ := inverse_prod_of_isUnit (Finset.Icc 1 (j + 1))
        fun i hi ↦ (hk_bd i (Finset.mem_Icc.mp hi).1).1
      have ha := absNorm_prod (Finset.Icc 1 (j + 1)) (b := fun _ ↦ (2 : ℝ))
        fun i hi ↦ (hk_bd i (Finset.mem_Icc.mp hi).1).2
      rw [Finset.prod_const, Nat.card_Icc, show j + 1 + 1 - 1 = j + 1 by omega] at ha
      exact ⟨hu, by rw [hinv]; exact ha⟩
  have hnum_Q : ∀ j, numTerm j =
      (PowerSeries.X ^ 2 * x213Series * Ring.inverse (1 - 2 * PowerSeries.X)) ^ (j + 1) *
        Q ^ Nat.choose (j + 2) 2 *
        Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) := fun j ↦ by
    dsimp only [numTerm]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl,
      inverse_mul_of_isUnit ((h1X_unit.pow _).mul (h12X_unit.pow _)) (hk_prod_bd j).1,
      inverse_mul_of_isUnit (h1X_unit.pow _) (h12X_unit.pow _),
      inverse_pow_of_isUnit h12X_unit,
      show Nat.choose (j + 1) 2 + 3 * (j + 1) = 2 * (j + 1) + Nat.choose (j + 2) 2 by
        have := hc_rel j; omega,
      pow_add PowerSeries.X, mul_pow, mul_pow, ← pow_mul PowerSeries.X 2 (j + 1)]
    linear_combination PowerSeries.X ^ (2 * (j + 1)) * x213Series ^ (j + 1) *
      Ring.inverse (1 - 2 * PowerSeries.X) ^ (j + 1) *
      Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) * hX_invP (Nat.choose (j + 2) 2)
  have hden_Q : ∀ j, denTerm j = numTerm j * Ring.inverse (1 - x213Series * Q ^ (j + 1)) :=
    fun j ↦ by
      have hfac : P ^ Nat.choose (j + 1) 2 * (1 - 2 * PowerSeries.X) ^ (j + 1) *
          (P ^ (j + 1) - x213Series * PowerSeries.X ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i =
          (P ^ Nat.choose (j + 2) 2 * (1 - 2 * PowerSeries.X) ^ (j + 1) *
            ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) * (1 - x213Series * Q ^ (j + 1)) := by
        have hp : P ^ (j + 1) - x213Series * PowerSeries.X ^ (j + 1) =
            P ^ (j + 1) * (1 - x213Series * Q ^ (j + 1)) := by
          rw [mul_sub, mul_one, mul_left_comm (P ^ (j + 1)) x213Series, hQi (j + 1)]
        rw [hp, hc_rel j, pow_add P]; ring
      have hu1 : IsUnit (P ^ Nat.choose (j + 2) 2 * (1 - 2 * PowerSeries.X) ^ (j + 1) *
          ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) :=
        ((h1X_unit.pow _).mul (h12X_unit.pow _)).mul (hk_prod_bd j).1
      dsimp only [denTerm, numTerm]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl, hfac,
        inverse_mul_of_isUnit hu1 (hxQ_bd (j + 1) (by omega)).1]; ring
  have hnum_abs : ∀ j, AbsSummableAt (numTerm j) s₀ ∧
      seriesNorm (numTerm j) s₀ ≤ (1 / 256 : ℝ) ^ (j + 1) := fun j ↦ by
    have hbase := absNorm_mul (a := (1 / 64) ^ 2 * (5 / 2)) (b := 2) (by positivity)
      (absNorm_mul (a := (1 / 64) ^ 2) (b := 5 / 2) (by positivity)
        ⟨absSummableAt_X_pow 2 s₀, by simp [s₀]⟩ hx_bd)
      ⟨h12X_inv.2.1, h12X_inv.2.2⟩
    have hbase_le :
        seriesNorm (PowerSeries.X ^ 2 * x213Series * Ring.inverse (1 - 2 * PowerSeries.X)) s₀ ≤
          1 / 512 := hbase.2.trans (by norm_num)
    have hpow_bd : AbsSummableAt
        ((PowerSeries.X ^ 2 * x213Series * Ring.inverse (1 - 2 * PowerSeries.X)) ^ (j + 1)) s₀ ∧
        seriesNorm
          ((PowerSeries.X ^ 2 * x213Series * Ring.inverse (1 - 2 * PowerSeries.X)) ^ (j + 1)) s₀ ≤
          (1 / 512 : ℝ) ^ (j + 1) :=
      ⟨hbase.1.pow (j + 1), (seriesNorm_pow_le hbase.1 (j + 1)).trans
        (pow_le_pow_left₀ (seriesNorm_nonneg _ _) hbase_le (j + 1))⟩
    have hQc : seriesNorm (Q ^ Nat.choose (j + 2) 2) s₀ ≤ 1 :=
      (seriesNorm_pow_le hQ_abs _).trans ((pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm _).trans
        (pow_le_one₀ (by norm_num) (by norm_num)))
    have h := absNorm_mul (a := (1 / 512) ^ (j + 1) * 1) (b := 2 ^ (j + 1)) (by positivity)
      (absNorm_mul (a := (1 / 512) ^ (j + 1)) (b := 1) (by positivity) hpow_bd
        ⟨hQ_abs.pow _, hQc⟩)
      (hk_prod_bd j).2
    rw [← hnum_Q j] at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [mul_one, ← mul_pow]; norm_num
  have hden_abs : ∀ j, AbsSummableAt (denTerm j) s₀ ∧
      seriesNorm (denTerm j) s₀ ≤ 2 * (1 / 256 : ℝ) ^ (j + 1) := fun j ↦ by
    have h := absNorm_mul (a := (1 / 256) ^ (j + 1)) (b := 2) (by positivity)
      (hnum_abs j) (hxQ_bd (j + 1) (by omega)).2
    rw [← hden_Q j] at h; exact ⟨h.1, h.2.trans_eq (by ring)⟩
  have hord_ge : ∀ j, ((3 * j + 1 : ℕ) : ℕ∞) ≤ ((PowerSeries.X : ℚ⟦X⟧) ^ (Nat.choose (j + 1) 2 +
      3 * (j + 1))).order := fun j ↦ by
    rw [PowerSeries.order_X_pow]; exact_mod_cast (by omega : 3 * j + 1 ≤ _ + _)
  have hsum_num : Summable numTerm := summable_of_order_ge_linear (c := 3) (by omega) fun j ↦ by
    dsimp only [numTerm]; rw [mul_assoc]
    exact ((hord_ge j).trans le_self_add).trans (PowerSeries.le_order_mul _ _)
  have hsum_den : Summable denTerm := summable_of_order_ge_linear (c := 3) (by omega) fun j ↦ by
    dsimp only [denTerm]; rw [mul_assoc]
    exact ((hord_ge j).trans le_self_add).trans (PowerSeries.le_order_mul _ _)
  have hcc_den : ∀ j, PowerSeries.constantCoeff (denTerm j) = 0 := fun j ↦ by
    dsimp only [denTerm]
    rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul,
      zero_mul]
  have hden_cc1 : PowerSeries.constantCoeff (1 + (1 - x213Series) * ∑' j : ℕ, denTerm j) = 1 := by
    simp [constantCoeff_tsum_of_order hsum_den hcc_den]
  have hden_unit : IsUnit (1 + (1 - x213Series) * ∑' j : ℕ, denTerm j) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hden_cc1 ▸ isUnit_one)
  have hgeom_256 : Summable fun j : ℕ ↦ (1 / 256 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨hT1_abs, _, _⟩ := seriesNorm_tsum_le hsum_num.hasSum (fun j ↦ (hnum_abs j).1)
    (fun j ↦ (hnum_abs j).2) hgeom_256
  obtain ⟨hT2_abs, _, hT2_norm⟩ := seriesNorm_tsum_le hsum_den.hasSum (fun j ↦ (hden_abs j).1)
    (fun j ↦ (hden_abs j).2) (hgeom_256.mul_left 2)
  have h1x_s_bd : AbsSummableAt (1 - x213Series) s₀ ∧ seriesNorm (1 - x213Series) s₀ ≤ 7 / 2 :=
    ⟨(absSummableAt_one s₀).sub hx_bd.1,
      (seriesNorm_sub_le (absSummableAt_one s₀) hx_bd.1).trans (by simp; linarith [hx_bd.2])⟩
  have hT2_le : seriesNorm (∑' j : ℕ, denTerm j) s₀ ≤ 2 / 255 := hT2_norm.trans (by
    have hg : ∑' j : ℕ, (1 / 256 : ℝ) ^ (j + 1) = 1 / 255 := by
      have hrew : (fun j : ℕ ↦ (1 / 256 : ℝ) ^ (j + 1)) =
          fun j ↦ (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ j := by ext j; rw [pow_succ']
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [tsum_mul_left, hg]; norm_num)
  have hW_den := absNorm_mul (a := 7 / 2) (b := 2 / 255) (by norm_num) h1x_s_bd
    ⟨hT2_abs, hT2_le⟩
  have hden_eq_sub : 1 + (1 - x213Series) * ∑' j : ℕ, denTerm j =
      1 - (-(1 - x213Series) * ∑' j : ℕ, denTerm j) := by ring
  have hden_inv := inv_one_sub_half_bd (W := -(1 - x213Series) * ∑' j : ℕ, denTerm j) (s := s₀)
    (by simp [constantCoeff_tsum_of_order hsum_den hcc_den])
    (by rw [neg_mul]; exact hW_den.1.neg)
    (by rw [neg_mul, seriesNorm_neg]; exact hW_den.2.trans (by norm_num))
  rw [← hden_eq_sub] at hden_inv
  have hrhs_abs : AbsSummableAt (((x213Series - 1) * (1 + ∑' j : ℕ, numTerm j)) *
      Ring.inverse (1 + (1 - x213Series) * ∑' j : ℕ, denTerm j)) s₀ :=
    ((hx_bd.1.sub (absSummableAt_one s₀)).mul ((absSummableAt_one s₀).add hT1_abs)).mul
      hden_inv.2.1
  refine ⟨hsum_num, hsum_den, hden_unit, eq_of_evalAt_eq_on_Ioo hs₀
    (absSummableAt_catalanAvoid21Series 2 1 3 (by norm_num [s₀])) hrhs_abs fun t ht ↦ ?_⟩
  have ht_le : |t| ≤ |s₀| := by rw [abs_of_pos ht.1, abs_of_pos hs₀]; exact ht.2.le
  have ht_lt : t ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨ht.1, ht.2.trans (by norm_num [s₀])⟩
  obtain ⟨hT1_t, hHas1_t, _⟩ := seriesNorm_tsum_le hsum_num.hasSum
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hnum_abs j).1).1)
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hnum_abs j).1).2.trans (hnum_abs j).2) hgeom_256
  obtain ⟨hT2_t, hHas2_t, _⟩ := seriesNorm_tsum_le hsum_den.hasSum
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hden_abs j).1).1)
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hden_abs j).1).2.trans (hden_abs j).2)
    (hgeom_256.mul_left 2)
  have hden_inv_t := (absSummableAt_of_abs_le ht_le hden_inv.2.1).1
  have h1X_e : AbsSummableAt P t ∧ evalAt P t = 1 - t :=
    ⟨(absSummableAt_one t).sub (absSummableAt_X t), evalAt_one_sub_X t⟩
  have h12X_e : AbsSummableAt (1 - 2 * PowerSeries.X) t ∧
      evalAt (1 - 2 * PowerSeries.X) t = 1 - 2 * t :=
    ⟨absSummableAt_one_sub_two_X t, evalAt_one_sub_two_X t⟩
  have hx_t : AbsSummableAt x213Series t ∧ evalAt x213Series t = x213 t := by
    have hdenQ_e : AbsSummableAt (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) t ∧
        evalAt (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) t = 1 - 3 * t + t ^ 2 := by
      have h3 : AbsSummableAt (3 * PowerSeries.X) t ∧ evalAt (3 * PowerSeries.X) t = 3 * t := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 3]
        exact absEval_mul ⟨absSummableAt_C 3 t, by simp⟩ ⟨absSummableAt_X t, evalAt_X t⟩
      exact absEval_add (absEval_sub ⟨absSummableAt_one t, evalAt_one t⟩ h3)
        ⟨absSummableAt_X_pow 2 t, evalAt_X_pow 2 t⟩
    have hinv_e := absEval_inv hdenQ_inv.1 hdenQ_e (absSummableAt_of_abs_le ht_le hdenQ_inv.2.1).1
    have hmul_e := absEval_mul h12X_e hinv_e
    rw [← x213Series_def] at hmul_e
    exact ⟨hmul_e.1, hmul_e.2.trans (by rw [← div_eq_mul_inv, x213_eq_rat ht_lt])⟩
  have hk_e : ∀ i, 1 ≤ i → AbsSummableAt (kSeries i) t ∧
      evalAt (kSeries i) t = k213 t (x213 t * (t / (1 - t)) ^ i) := fun i hi ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.1, ht_lt.2]
    have h2t : 1 - 2 * t ≠ 0 := by linarith [ht.1, ht_lt.2]
    have h1X_inv_t := (absSummableAt_of_abs_le ht_le h1X_inv.2.1).1
    have h12X_inv_t := (absSummableAt_of_abs_le ht_le h12X_inv.2.1).1
    have hP_e : AbsSummableAt (P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i)) t ∧
        evalAt (P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i)) t =
          (1 - t) ^ i * ((1 - t) ^ i - x213 t * t ^ i) :=
      absEval_mul (absEval_pow h1X_e i) (absEval_sub (absEval_pow h1X_e i)
        (absEval_mul hx_t ⟨absSummableAt_X_pow i t, evalAt_X_pow i t⟩))
    have hfac : P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i) =
        P ^ (2 * i) * (1 - x213Series * Q ^ i) := by
      rw [two_mul, pow_add, mul_sub, mul_sub, mul_one]
      have h : P ^ i * P ^ i * (x213Series * Q ^ i) =
          P ^ i * (x213Series * (P ^ i * Q ^ i)) := by ring
      rw [h, hQi i]
    have hP_inv_t : AbsSummableAt (Ring.inverse (P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i)))
        t := by
      rw [hfac, inverse_mul_of_isUnit (h1X_unit.pow (2 * i)) (hxQ_bd i hi).1,
        inverse_pow_of_isUnit h1X_unit]
      exact (h1X_inv_t.pow (2 * i)).mul (absSummableAt_of_abs_le ht_le (hxQ_bd i hi).2.1).1
    have hP_unit : IsUnit (P ^ i * (P ^ i - x213Series * PowerSeries.X ^ i)) :=
      hfac ▸ (h1X_unit.pow (2 * i)).mul (hxQ_bd i hi).1
    have h1_e := absEval_mul (absEval_mul (absEval_pow hx_t 2)
      ⟨absSummableAt_X_pow (2 * i + 1) t, evalAt_X_pow (2 * i + 1) t⟩)
      (absEval_inv hP_unit hP_e hP_inv_t)
    have h2_e := absEval_mul (absEval_mul hx_t
      ⟨absSummableAt_X_pow (i + 3) t, evalAt_X_pow (i + 3) t⟩)
      (absEval_inv ((h1X_unit.pow (i + 1)).mul h12X_unit)
        (absEval_mul (absEval_pow h1X_e (i + 1)) h12X_e)
        (by rw [inverse_mul_of_isUnit (h1X_unit.pow (i + 1)) h12X_unit,
              inverse_pow_of_isUnit h1X_unit]
            exact (h1X_inv_t.pow (i + 1)).mul h12X_inv_t))
    have htot := absEval_add (absEval_add ⟨absSummableAt_one t, evalAt_one t⟩ h1_e) h2_e
    dsimp only [kSeries]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl]
    refine ⟨htot.1, htot.2.trans ?_⟩
    rw [k213_def, div_pow, show 2 * i + 1 = i + i + 1 by omega, pow_add t, pow_add t,
      pow_add t i 3, pow_succ (1 - t) i,
      show (x213 t * (t ^ i / (1 - t) ^ i)) ^ 2 =
        x213 t ^ 2 * (t ^ i * t ^ i / ((1 - t) ^ i * (1 - t) ^ i)) by
        rw [mul_pow, div_pow, sq, sq, sq]]
    have hden_ne : (1 - t) ^ i - x213 t * t ^ i ≠ 0 := by
      have hxb := (x213_bounds ht_lt).2.2.2; rw [mul_div_assoc] at hxb
      have hpow : (t / (1 - t)) ^ i ≤ t / (1 - t) := pow_le_of_le_one (div_nonneg ht.1.le
        (by linarith [ht_lt.2])) ((div_lt_one (by linarith [ht_lt.2])).mpr
        (by linarith [ht_lt.2])).le (by omega)
      have hx0 : 0 ≤ x213 t := by linarith [(x213_bounds ht_lt).1]
      have hxi1 : x213 t * (t / (1 - t)) ^ i < 1 :=
        (mul_le_mul_of_nonneg_left hpow hx0).trans_lt (by linarith)
      have hfac' : (1 - t) ^ i - x213 t * t ^ i =
          (1 - t) ^ i * (1 - x213 t * (t / (1 - t)) ^ i) := by
        rw [mul_sub, mul_one, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ h1t)]
      rw [hfac']; exact mul_ne_zero (pow_ne_zero _ h1t) (by linarith)
    have h1xi_ne : 1 - x213 t * (t ^ i / (1 - t) ^ i) ≠ 0 := by
      have hfac' : (1 - t) ^ i * (1 - x213 t * (t ^ i / (1 - t) ^ i)) =
          (1 - t) ^ i - x213 t * t ^ i := by
        rw [mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ h1t)]
      intro h; apply hden_ne; rw [← hfac', h, mul_zero]
    field_simp [h1t, h2t, hden_ne, h1xi_ne]
  have hk_prod_e : ∀ j, AbsSummableAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)) t ∧
      evalAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)) t =
        (∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i))⁻¹ := fun j ↦
    absEval_inv (hk_prod_bd j).1 (absEval_prod _ fun i hi ↦ hk_e i (Finset.mem_Icc.mp hi).1)
      (absSummableAt_of_abs_le ht_le (hk_prod_bd j).2.1).1
  have h12X_inv_t := (absSummableAt_of_abs_le ht_le h12X_inv.2.1).1
  have h1X_inv_t := (absSummableAt_of_abs_le ht_le h1X_inv.2.1).1
  have ht1_eval : ∀ j, evalAt (numTerm j) t =
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213 t ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i)) := fun j ↦ by
    have hu_den : IsUnit (P ^ Nat.choose (j + 2) 2 * (1 - 2 * PowerSeries.X) ^ (j + 1) *
        ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i) :=
      ((h1X_unit.pow _).mul (h12X_unit.pow _)).mul (hk_prod_bd j).1
    have hinv_den : AbsSummableAt (Ring.inverse (P ^ Nat.choose (j + 2) 2 *
        (1 - 2 * PowerSeries.X) ^ (j + 1) * ∏ i ∈ Finset.Icc 1 (j + 1), kSeries i)) t := by
      rw [inverse_mul_of_isUnit ((h1X_unit.pow _).mul (h12X_unit.pow _)) (hk_prod_bd j).1,
        inverse_mul_of_isUnit (h1X_unit.pow _) (h12X_unit.pow _),
        inverse_pow_of_isUnit h1X_unit, inverse_pow_of_isUnit h12X_unit]
      exact ((h1X_inv_t.pow _).mul (h12X_inv_t.pow _)).mul (hk_prod_e j).1
    have h := (absEval_mul (absEval_mul
      ⟨absSummableAt_X_pow (Nat.choose (j + 1) 2 + 3 * (j + 1)) t,
        evalAt_X_pow (Nat.choose (j + 1) 2 + 3 * (j + 1)) t⟩
      (absEval_pow hx_t (j + 1)))
      (absEval_inv hu_den (absEval_mul (absEval_mul (absEval_pow h1X_e (Nat.choose (j + 2) 2))
        (absEval_pow h12X_e (j + 1)))
        (absEval_prod (Finset.Icc 1 (j + 1)) fun i hi ↦ hk_e i (Finset.mem_Icc.mp hi).1))
        hinv_den)).2
    dsimp only [numTerm]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl, h, ← div_eq_mul_inv]
  have ht2_eval : ∀ j, evalAt (denTerm j) t =
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x213 t ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
          ((1 - t) ^ (j + 1) - x213 t * t ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i)) := fun j ↦ by
    have hinv := absEval_inv (hxQ_bd (j + 1) (by omega)).1
      (absEval_sub ⟨absSummableAt_one t, evalAt_one t⟩ (absEval_mul hx_t
        (absEval_pow (absEval_mul ⟨absSummableAt_X t, evalAt_X t⟩
          (absEval_inv h1X_unit h1X_e h1X_inv_t)) (j + 1))))
      (absSummableAt_of_abs_le ht_le (hxQ_bd (j + 1) (by omega)).2.1).1
    have he := (absEval_mul ⟨(absSummableAt_of_abs_le ht_le (hnum_abs j).1).1, ht1_eval j⟩ hinv).2
    rw [← hden_Q j] at he; rw [he]
    have h1t : 1 - t ≠ 0 := by linarith [ht.1, ht_lt.2]
    have h1x_ne : 1 - x213 t * (t / (1 - t)) ^ (j + 1) ≠ 0 := by
      have h1 := (x213_bounds ht_lt).2.2.2; rw [mul_div_assoc] at h1
      have hpow : (t / (1 - t)) ^ (j + 1) ≤ t / (1 - t) := pow_le_of_le_one (div_nonneg ht.1.le
        (by linarith [ht_lt.2])) ((div_lt_one (by linarith [ht_lt.2])).mpr
        (by linarith [ht_lt.2])).le (Nat.succ_ne_zero j)
      have hx0 : 0 ≤ x213 t := by linarith [(x213_bounds ht_lt).1]
      linarith [mul_le_mul_of_nonneg_left hpow hx0]
    have hsub_ne : (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) ≠ 0 := by
      have : (1 - t) ^ (j + 1) * (1 - x213 t * (t / (1 - t)) ^ (j + 1)) =
          (1 - t) ^ (j + 1) - x213 t * t ^ (j + 1) := by
        rw [mul_sub, mul_one, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ h1t)]
      rw [← this]; exact mul_ne_zero (pow_ne_zero _ h1t) h1x_ne
    have hpk_ne : ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x213 t * (t / (1 - t)) ^ i) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (Finset.one_le_prod₀ fun i hi ↦
        k213_iter_ge_one ht_lt (Finset.mem_Icc.mp hi).1)).ne'
    have h2t : 1 - 2 * t ≠ 0 := by linarith [ht.1, ht_lt.2]
    rw [← div_eq_mul_inv, hc_rel j, pow_add (1 - t)]
    field_simp [h1t, h2t, hsub_ne, hpk_ne]
    rw [div_pow, show 1 - x213 t * (t ^ (j + 1) / (1 - t) ^ (j + 1)) =
        ((1 - t) ^ (j + 1) - x213 t * t ^ (j + 1)) / (1 - t) ^ (j + 1) by
      field_simp [pow_ne_zero (j + 1) h1t]]
    field_simp [pow_ne_zero (j + 1) h1t, hsub_ne]
  have hgf_eq := (c21_213_real_gf_eq ht_lt).2.2.2
  rw [(hasSum_catalanAvoid21Series_real 2 1 3
    (by rw [abs_of_pos ht.1]; linarith [ht_lt.2])).tsum_eq] at hgf_eq
  have hnum_e := absEval_mul (absEval_sub hx_t ⟨absSummableAt_one t, evalAt_one t⟩)
    (absEval_add ⟨absSummableAt_one t, evalAt_one t⟩ ⟨hT1_t, hHas1_t.tsum_eq.symm⟩)
  have hden_e := absEval_add ⟨absSummableAt_one t, evalAt_one t⟩
    (absEval_mul (absEval_sub ⟨absSummableAt_one t, evalAt_one t⟩ hx_t)
      ⟨hT2_t, hHas2_t.tsum_eq.symm⟩)
  have hinv_e := absEval_inv hden_unit hden_e hden_inv_t
  rw [evalAt_mul hnum_e.1 hinv_e.1, hnum_e.2, hinv_e.2, ← div_eq_mul_inv, hgf_eq]
  simp_rw [ht1_eval, ht2_eval]

/-- Source discrepancy counterexample for `\label{21-3thm}`: at `t = 1 / 32 ∈ Set.Ioo (0 : ℝ) (1
/ 16)`,
replacing `2t(1 - 3t + t^2)` with the printed denominator `2t(1 - 3x + t^2)` admits no real fixed
point `x_val`, and evaluating one step at `x213 t` yields `x_bad < 0` with `k213 t x_bad ≠ 0`,
convergent numerator and denominator series, nonzero outer denominator, and a strictly negative
right-hand side whereas `∑' n, (c21 2 1 3 (n + 1) : ℝ) * t ^ (n + 1) > 0`. -/
theorem errata_21_3thm_denom_counterexample :
    let t : ℝ := 1 / 32
    let num : ℝ := 1 - 3 * t + 2 * t ^ 2 - t ^ 3 -
      Real.sqrt (1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 - 12 * t ^ 5 + t ^ 6)
    let x_bad : ℝ := num / (2 * t * (1 - 3 * x213 t + t ^ 2))
    let numTermBad : ℕ → ℝ := fun j ↦
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x_bad ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i))
    let denTermBad : ℕ → ℝ := fun j ↦
      (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * x_bad ^ (j + 1)) /
        ((1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
          ((1 - t) ^ (j + 1) - x_bad * t ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i))
    let rhsBad : ℝ :=
      ((x_bad - 1) * (1 + ∑' j : ℕ, numTermBad j)) /
        (1 + (1 - x_bad) * ∑' j : ℕ, denTermBad j)
    t ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧
      (¬ ∃ x_val : ℝ, x_val = num / (2 * t * (1 - 3 * x_val + t ^ 2))) ∧
      x_bad < 0 ∧ k213 t x_bad ≠ 0 ∧ Summable numTermBad ∧ Summable denTermBad ∧
      1 + (1 - x_bad) * ∑' j : ℕ, denTermBad j ≠ 0 ∧
      rhsBad < 0 ∧ 0 < ∑' n : ℕ, (c21 2 1 3 (n + 1) : ℝ) * t ^ (n + 1) := by
  intro t num x_bad numTermBad denTermBad rhsBad
  have ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16) := by dsimp only [t]; constructor <;> norm_num
  have hsqrt : Real.sqrt (1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 -
      12 * t ^ 5 + t ^ 6) = 1 - 5 * t + 6 * t ^ 2 - t ^ 3 := by
    have hsq : 1 - 10 * t + 37 * t ^ 2 - 62 * t ^ 3 + 46 * t ^ 4 - 12 * t ^ 5 + t ^ 6 =
        (1 - 5 * t + 6 * t ^ 2 - t ^ 3) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by dsimp only [t]; norm_num)]
  have hnum_val : num = 15 / 256 := by dsimp only [num]; rw [hsqrt]; dsimp only [t]; norm_num
  have hno_root : ¬ ∃ x_val : ℝ, x_val = num / (2 * t * (1 - 3 * x_val + t ^ 2)) := by
    rintro ⟨x_val, hx⟩
    rw [hnum_val] at hx
    by_cases hd : 1 - 3 * x_val + t ^ 2 = 0
    · rw [hd, mul_zero, div_zero] at hx; subst hx; dsimp only [t] at hd; norm_num at hd
    · have hne : 2 * t * (1 - 3 * x_val + t ^ 2) ≠ 0 := by
        refine mul_ne_zero (by dsimp only [t]; norm_num) hd
      have hmul := (eq_div_iff hne).mp hx
      dsimp only [t] at hmul
      nlinarith [sq_nonneg (x_val - 1025 / 6144)]
  have hx213_val : x213 t = 960 / 929 := by rw [x213_eq_rat ht]; dsimp only [t]; norm_num
  have hxbad_val : x_bad = -891840 / 1996895 := by
    dsimp only [x_bad]; rw [hnum_val, hx213_val]; dsimp only [t]; norm_num
  have hxbad_neg : x_bad < 0 := by rw [hxbad_val]; norm_num
  have hxbad_bd : -(1 / 2 : ℝ) ≤ x_bad := by rw [hxbad_val]; norm_num
  have hk_ne : k213 t x_bad ≠ 0 := by
    rw [k213_def, hxbad_val]; dsimp only [t]; norm_num
  have hki_ge : ∀ i, 1 ≤ i → (1 / 2 : ℝ) ≤ k213 t (x_bad * (t / (1 - t)) ^ i) := fun i hi ↦ by
    have hq_val : t / (1 - t) = 1 / 31 := by dsimp only [t]; norm_num
    have hpow : (t / (1 - t)) ^ i ≤ 1 / 31 := by
      rw [hq_val]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_nn : 0 ≤ (t / (1 - t)) ^ i := by rw [hq_val]; positivity
    have hxi_abs : |x_bad * (t / (1 - t)) ^ i| ≤ 1 / 62 := by
      rw [abs_mul, abs_of_nonneg hpow_nn, abs_of_neg hxbad_neg]
      nlinarith
    have h1xi_pos : 0 < 1 - x_bad * (t / (1 - t)) ^ i := by linarith [(abs_le.mp hxi_abs).2]
    have ht1 : (1 - t) * (1 - 2 * t) = 465 / 512 := by dsimp only [t]; norm_num
    have hp1 : 0 ≤ (x_bad * (t / (1 - t)) ^ i) ^ 2 * t / (1 - x_bad * (t / (1 - t)) ^ i) := by
      have : 0 ≤ t := by dsimp only [t]; norm_num
      positivity
    have hp2 : -(1 / 2 : ℝ) ≤ x_bad * (t / (1 - t)) ^ i * t ^ 3 / ((1 - t) * (1 - 2 * t)) := by
      rw [ht1]; have := (abs_le.mp hxi_abs).1; dsimp only [t]; linarith
    rw [k213_def]; linarith
  have hgeom : Summable fun j : ℕ ↦ (1 / 512 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hc_rel : ∀ j, Nat.choose (j + 2) 2 = Nat.choose (j + 1) 2 + (j + 1) := fun j ↦ by
    rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm]
  have hkp_ge : ∀ j, (1 / 2 : ℝ) ^ (j + 1) ≤
      ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i) := fun j ↦ by
    induction j with
    | zero => simpa using hki_ge 1 le_rfl
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), pow_succ]
      exact mul_le_mul ih (hki_ge (k + 2) (by omega)) (by norm_num)
        (le_trans (by positivity) ih)
  have hnum_bd : ∀ j, |numTermBad j| ≤ (1 / 512 : ℝ) ^ (j + 1) := fun j ↦ by
    have hkp := hkp_ge j
    have h1t_pos : 0 < 1 - t := by dsimp only [t]; norm_num
    have h2t_pos : 0 < 1 - 2 * t := by dsimp only [t]; norm_num
    have hnum_abs : |numTermBad j| =
        (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * |x_bad| ^ (j + 1)) /
          ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
            ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i)) := by
      dsimp only [numTermBad]
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by dsimp only [t]; positivity),
        abs_mul, abs_mul, abs_of_pos (pow_pos h1t_pos _), abs_of_pos (pow_pos h2t_pos _),
        abs_of_pos (lt_of_lt_of_le (by positivity) hkp)]
    have hfac : t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) / (1 - t) ^ Nat.choose (j + 2) 2 ≤
        t ^ (2 * (j + 1)) := by
      rw [show Nat.choose (j + 1) 2 + 3 * (j + 1) = 2 * (j + 1) + Nat.choose (j + 2) 2 by
          rw [hc_rel j]; omega, pow_add, mul_div_assoc, ← div_pow]
      exact mul_le_of_le_one_right (by dsimp only [t]; positivity)
        (pow_le_one₀ (by dsimp only [t]; norm_num) (by dsimp only [t]; norm_num))
    have hxabs_le : |x_bad| ≤ 1 / 2 := by rw [abs_of_neg hxbad_neg]; linarith
    have hbase : t ^ 2 * |x_bad| / ((1 - 2 * t) * (1 / 2)) ≤ 1 / 512 := by
      have h2tv : 1 - 2 * t = 15 / 16 := by dsimp only [t]; norm_num
      rw [h2tv, div_le_iff₀ (by norm_num)]; dsimp only [t]; linarith
    rw [hnum_abs]
    calc (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * |x_bad| ^ (j + 1)) /
          ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
            ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i))
        ≤ (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * |x_bad| ^ (j + 1)) /
          ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1)) :=
          div_le_div_of_nonneg_left (by dsimp only [t]; positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hkp (by positivity))
      _ = (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) / (1 - t) ^ Nat.choose (j + 2) 2) *
            |x_bad| ^ (j + 1) / ((1 - 2 * t) ^ (j + 1) * (1 / 2) ^ (j + 1)) := by ring
      _ ≤ (t ^ (2 * (j + 1)) * |x_bad| ^ (j + 1)) / ((1 - 2 * t) ^ (j + 1) * (1 / 2) ^ (j + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity))
            (by positivity)
      _ = (t ^ 2 * |x_bad| / ((1 - 2 * t) * (1 / 2))) ^ (j + 1) := by
          rw [pow_mul, ← mul_pow, ← mul_pow, ← div_pow]
      _ ≤ (1 / 512 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (by dsimp only [t]; positivity) hbase _
  have hden_bd : ∀ j, |denTermBad j| ≤ (1 / 512 : ℝ) ^ (j + 1) := fun j ↦ by
    have h1t_pos : 0 < 1 - t := by dsimp only [t]; norm_num
    have h2t_pos : 0 < 1 - 2 * t := by dsimp only [t]; norm_num
    have hsub_ge : (1 - t) ^ (j + 1) ≤ (1 - t) ^ (j + 1) - x_bad * t ^ (j + 1) := by
      have : 0 ≤ -x_bad * t ^ (j + 1) := mul_nonneg (by linarith) (by dsimp only [t]; positivity)
      linarith
    have hsub_pos : 0 < (1 - t) ^ (j + 1) - x_bad * t ^ (j + 1) :=
      lt_of_lt_of_le (pow_pos h1t_pos _) hsub_ge
    have hkp := hkp_ge j
    have hkp_pos : 0 < ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i) :=
      lt_of_lt_of_le (by positivity) hkp
    have hden_abs : |denTermBad j| =
        (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * |x_bad| ^ (j + 1)) /
          ((1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
            ((1 - t) ^ (j + 1) - x_bad * t ^ (j + 1)) *
            ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i)) := by
      dsimp only [denTermBad]
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by dsimp only [t]; positivity),
        abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos h1t_pos _), abs_of_pos (pow_pos h2t_pos _),
        abs_of_pos hsub_pos, abs_of_pos hkp_pos]
    have hnum_abs : |numTermBad j| =
        (t ^ (Nat.choose (j + 1) 2 + 3 * (j + 1)) * |x_bad| ^ (j + 1)) /
          ((1 - t) ^ Nat.choose (j + 2) 2 * (1 - 2 * t) ^ (j + 1) *
            ∏ i ∈ Finset.Icc 1 (j + 1), k213 t (x_bad * (t / (1 - t)) ^ i)) := by
      dsimp only [numTermBad]
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by dsimp only [t]; positivity),
        abs_mul, abs_mul, abs_of_pos (pow_pos h1t_pos _), abs_of_pos (pow_pos h2t_pos _),
        abs_of_pos hkp_pos]
    have hle_num : |denTermBad j| ≤ |numTermBad j| := by
      rw [hden_abs, hnum_abs, hc_rel j, pow_add (1 - t) (Nat.choose (j + 1) 2) (j + 1)]
      refine div_le_div_of_nonneg_left (by dsimp only [t]; positivity) (by positivity) ?_
      have hmul1 : (1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) * (1 - t) ^ (j + 1) ≤
          (1 - t) ^ Nat.choose (j + 1) 2 * (1 - 2 * t) ^ (j + 1) *
            ((1 - t) ^ (j + 1) - x_bad * t ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hsub_ge (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 hkp_pos.le
      linarith
    exact hle_num.trans (hnum_bd j)
  have hnum_norm_sum : Summable fun j ↦ ‖numTermBad j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa [Real.norm_eq_abs] using hnum_bd j) hgeom
  have hden_norm_sum : Summable fun j ↦ ‖denTermBad j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa [Real.norm_eq_abs] using hden_bd j) hgeom
  have hnum_sum : Summable numTermBad := hnum_norm_sum.of_norm
  have hden_sum : Summable denTermBad := hden_norm_sum.of_norm
  have hsum_512 : ∑' j : ℕ, (1 / 512 : ℝ) ^ (j + 1) = 1 / 511 := by
    have hrew : (fun j : ℕ ↦ (1 / 512 : ℝ) ^ (j + 1)) =
        fun j ↦ (1 / 512 : ℝ) * (1 / 512 : ℝ) ^ j := by ext j; rw [pow_succ']
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hnum_tsum_ge : -(1 / 511 : ℝ) ≤ ∑' j : ℕ, numTermBad j := by
    have h1 := (norm_tsum_le_tsum_norm hnum_norm_sum).trans
      (hnum_norm_sum.tsum_le_tsum (fun j ↦ by simpa [Real.norm_eq_abs] using hnum_bd j) hgeom)
    rw [hsum_512, Real.norm_eq_abs] at h1; linarith [(abs_le.mp h1).1]
  have hden_tsum_abs : |∑' j : ℕ, denTermBad j| ≤ 1 / 511 := by
    have h1 := (norm_tsum_le_tsum_norm hden_norm_sum).trans
      (hden_norm_sum.tsum_le_tsum (fun j ↦ by simpa [Real.norm_eq_abs] using hden_bd j) hgeom)
    rwa [hsum_512, Real.norm_eq_abs] at h1
  have hden_outer_pos : 0 < 1 + (1 - x_bad) * ∑' j : ℕ, denTermBad j := by
    have h1 : 0 ≤ 1 - x_bad := by linarith
    have h2 : 1 - x_bad ≤ 3 / 2 := by linarith
    have h3 : -(1 / 511 : ℝ) ≤ ∑' j : ℕ, denTermBad j := (abs_le.mp hden_tsum_abs).1
    nlinarith
  have hnum_outer_neg : (x_bad - 1) * (1 + ∑' j : ℕ, numTermBad j) < 0 := by
    have h1 : x_bad - 1 < 0 := by linarith
    have h2 : 0 < 1 + ∑' j : ℕ, numTermBad j := by linarith
    exact mul_neg_of_neg_of_pos h1 h2
  have hrhs_neg : rhsBad < 0 := div_neg_of_neg_of_pos hnum_outer_neg hden_outer_pos
  have hgf_pos : 0 < ∑' n : ℕ, (c21 2 1 3 (n + 1) : ℝ) * t ^ (n + 1) := by
    have hs := (hasSum_catalanAvoid21Series_real 2 1 3 (t := t) (by norm_num [t])).summable
    have hle := hs.le_tsum 0 fun n _ ↦ by dsimp only [t]; positivity
    have hc1 : c21 2 1 3 1 = 1 := by decide
    simp only [zero_add, pow_one, hc1, Nat.cast_one, one_mul] at hle
    dsimp only [t] at hle ⊢; linarith
  exact ⟨ht, hno_root, hxbad_neg, hk_ne, hnum_sum, hden_sum, hden_outer_pos.ne', hrhs_neg, hgf_pos⟩

end Papers.arxiv_2405_12435

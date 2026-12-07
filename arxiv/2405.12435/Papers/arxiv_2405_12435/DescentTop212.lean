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

public import Papers.arxiv_2405_12435.DescentTopComb
public import Papers.arxiv_2405_12435.DescentTopSeries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generating Function for Catalan Words Avoiding `21-2`

This module formalizes the `21-2` avoidance results of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`), proved under standard
Lean axioms:

- **Last-letter refinement and recurrence** (`catalanAvoid21_212_last`, `u212`,
  `avoidsVincular21_212_iff_lt_of_isCatalanWord`, `avoidsVincular21_212_iff_descentTopsWithLast`,
  `u212_one_right`, `u212_sub_le`, `u212_rec_nat`, `u212_rec_int`).
- **Bivariate functional equation** (`u212Bivar`, `u212Bivar_func_eq`).
- **Explicit real and formal generating functions** (`x212`, `k212`, `c21_212_real_gf_eq`,
  `catalanAvoid21Series_212_eq`).

## Main declarations

- `Papers.arxiv_2405_12435.catalanAvoid21_212_last`, `u212`, `u212_sub_le`, `u212_rec_int`
- `Papers.arxiv_2405_12435.u212Bivar`, `u212Bivar_func_eq`, `x212`, `k212`
- `Papers.arxiv_2405_12435.c21_212_real_gf_eq`, `catalanAvoid21Series_212_eq`

## Source correspondence

- `main.tex`, Subsection 3.2 (`21-2`): last-letter recurrence
  (`\label{21-2lem1}`, `\eqref{21-2lem1e1}`, `\eqref{21-2lem1e2}`), bivariate functional equation
  (`\label{21-2lem2}`, `\eqref{21-2lem2e1}`), and explicit generating function (`\label{21-2thm}`,
  `\eqref{21-2thme1}`).

## Formalization Notes

None in statements (a minor proof-display typo writing `u(t; xt/(1-x))` for `u(t; xt/(1-t))` is
stated correctly in `\eqref{21-2lem2e1}` and `\eqref{21-2funeq1}`).
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Last-letter refinement `u_n(a)` and recurrence for `21-2` -/

/-- Subset `U_{n,a}` of `21-2`-avoiding Catalan words of length `n` with final letter `a`. -/
def catalanAvoid21_212_last (n a : ℕ) : Finset (List ℕ) :=
  (catalanAvoid21 2 1 2 n).filter fun w ↦ w.getLast? = some a

theorem catalanAvoid21_212_last_def (n a : ℕ) :
    catalanAvoid21_212_last n a =
      (catalanAvoid21 2 1 2 n).filter fun w ↦ w.getLast? = some a := by
  unfold catalanAvoid21_212_last; rfl

@[simp, grind =] theorem mem_catalanAvoid21_212_last_iff {n a : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21_212_last n a ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular21 2 1 2 w ∧ w.getLast? = some a := by
  simp [catalanAvoid21_212_last_def, and_assoc]

/-- Number `u_n(a) = |U_{n,a}|` of `21-2`-avoiding Catalan words of length `n` ending in `a`. -/
def u212 (n a : ℕ) : ℕ := (catalanAvoid21_212_last n a).card

theorem u212_def (n a : ℕ) : u212 n a = (catalanAvoid21_212_last n a).card := by
  unfold u212; rfl

/-- Support condition: `u_n(a) = 0` unless `1 ≤ n ∧ 1 ≤ a ∧ a ≤ n`. -/
theorem u212_eq_zero_of_outside {n a : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ a ∧ a ≤ n)) : u212 n a = 0 := by
  rw [u212_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; obtain ⟨hlen, hcat, _, hlast⟩ := mem_catalanAvoid21_212_last_iff.mp hw
  have hne : w ≠ [] := by rintro rfl; simp at hlast
  have ha_eq : w.getLast hne = a := Option.some.inj (List.getLast?_eq_some_getLast hne ▸ hlast)
  have ha_mem := mem_Icc_of_isCatalanWord hcat (ha_eq ▸ List.getLast_mem hne)
  have hn1 : 1 ≤ n := by have := List.length_pos_iff.mpr hne; omega
  exact h ⟨hn1, ha_mem.1, hlen ▸ ha_mem.2⟩

@[simp] theorem u212_zero_left (a : ℕ) : u212 0 a = 0 := u212_eq_zero_of_outside (by omega)
@[simp] theorem u212_zero_right (n : ℕ) : u212 n 0 = 0 := u212_eq_zero_of_outside (by omega)
theorem u212_eq_zero_of_lt {n a : ℕ} (h : n < a) : u212 n a = 0 :=
  u212_eq_zero_of_outside (by omega)

/-- Partition of `c_n(21-2)` by final letter `a ∈ {1, …, n}` for `n ≥ 1`. -/
theorem c21_212_eq_sum_u212 {n : ℕ} (hn : 1 ≤ n) :
    c21 2 1 2 n = ∑ a ∈ Finset.Icc 1 n, u212 n a := by
  change (catalanAvoid21 2 1 2 n).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ w.getLast?.getD 0) (t := Finset.Icc 1 n)
    fun w hw ↦ by
      obtain ⟨hlen, hcat, _⟩ := mem_catalanAvoid21_iff.mp (Finset.mem_coe.mp hw)
      have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
      dsimp only; rw [Finset.mem_coe, List.getLast?_eq_some_getLast hne, Option.getD_some]
      have hm := mem_Icc_of_isCatalanWord hcat (List.getLast_mem hne)
      exact Finset.mem_Icc.mpr ⟨hm.1, hlen ▸ hm.2⟩]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [u212_def, catalanAvoid21_212_last_def]; congr 1; ext w
  simp only [Finset.mem_filter, mem_catalanAvoid21_iff]
  refine ⟨fun ⟨⟨hl, hc, ha⟩, hd⟩ ↦ ?_, fun ⟨⟨hl, hc, ha⟩, hlast⟩ ↦ ?_⟩
  · have hne : w ≠ [] := by rintro rfl; simp at hl; omega
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some] at hd
    exact ⟨⟨hl, hc, ha⟩, hd ▸ List.getLast?_eq_some_getLast hne⟩
  · rw [hlast, Option.getD_some]; exact ⟨⟨hl, hc, ha⟩, rfl⟩

private lemma isTripleOrderIso_212_iff {x y z : ℕ} :
    IsTripleOrderIso x y z 2 1 2 ↔ y < x ∧ z = x :=
  ⟨fun ⟨_, h10, _, _, _, _⟩ ↦ by omega,
    by rintro ⟨hyx, rfl⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

private lemma avoidsVincular21_212_raw_iff {w : List ℕ} :
    AvoidsVincular21 2 1 2 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          w[k]'hk ≠ w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) :=
  ⟨fun hav i k hik hk hd heq ↦ hav ⟨i, k, hik, hk, isTripleOrderIso_212_iff.mpr ⟨hd, heq⟩⟩,
    fun hall ⟨i, k, hik, hk, hiso⟩ ↦
      hall i k hik hk (isTripleOrderIso_212_iff.mp hiso).1 (isTripleOrderIso_212_iff.mp hiso).2⟩

/-- For any step word `w`, avoiding `21-2` is equivalent to every entry strictly to the right of a
descent being strictly smaller than the descent top. -/
theorem avoidsVincular21_212_iff_lt_of_isStepWord {w : List ℕ} (hw : IsStepWord w) :
    AvoidsVincular21 2 1 2 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          w[k]'hk < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) := by
  rw [avoidsVincular21_212_raw_iff]
  refine ⟨fun hav i k hik hk hdesc ↦ ?_, fun hall i k hik hk hd ↦ (hall i k hik hk hd).ne⟩
  by_contra hge; push Not at hge
  have haux : ∀ d : ℕ, (hd_lt : i + 2 + d < w.length) →
      w[i]'(by omega) ≤ w[i + 2 + d] → False := by
    intro d; induction d with
    | zero =>
      intro hd_lt hle; have hs := hw.2 (i + 1) (by omega)
      have h20 : w[i + 2 + 0] = w[i + 2] := rfl
      have h11 : w[i + 1 + 1] = w[i + 2] := rfl
      exact hav i (i + 2) (by omega) (by omega) hdesc (by omega)
    | succ d ih =>
      intro hd_lt hle
      by_cases hprev : w[i]'(by omega) ≤ w[i + 2 + d]'(by omega)
      · exact ih (by omega) hprev
      · have hs := hw.2 (i + 2 + d) (by omega)
        have hidx : w[(i + 2 + d) + 1]'(by omega) = w[i + 2 + (d + 1)] := by congr 1
        exact hav i (i + 2 + (d + 1)) (by omega) hd_lt hdesc (by omega)
  exact haux (k - (i + 2)) (by omega) (by convert hge using 2; omega)

/-- Descent-top characterization for Catalan words: `w` avoids `21-2` iff every entry after a
descent `w[i] > w[i + 1]` is strictly less than `w[i]`. -/
theorem avoidsVincular21_212_iff_lt_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 2 1 2 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          w[k]'hk < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) :=
  avoidsVincular21_212_iff_lt_of_isStepWord hw.1

/-- Subsequence characterization: a Catalan word `w` avoids `21-2` iff the sequence
`descentTopsWithLast w` of its descent tops followed by its final letter is strictly decreasing. -/
theorem avoidsVincular21_212_iff_descentTopsWithLast {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 2 1 2 w ↔ (descentTopsWithLast w).Pairwise (· > ·) :=
  (avoidsVincular21_212_iff_lt_of_isCatalanWord hw).trans
    (post_descent_rel_iff_pairwise_descentTopsWithLast (· > ·) id fun h1 h2 ↦ by omega)

@[simp] theorem u212_one_one : u212 1 1 = 1 := by decide

/-- First-column recurrence: for `n ≥ 2`, `u_n(1) = ∑_{j=1}^{n-1} u_{n-1}(j)`. -/
theorem u212_one_right {n : ℕ} (hn : 2 ≤ n) :
    u212 n 1 = ∑ j ∈ Finset.Icc 1 (n - 1), u212 (n - 1) j := by
  rw [← c21_212_eq_sum_u212 (by omega), u212_def]; change _ = (catalanAvoid21 2 1 2 (n - 1)).card
  refine (Finset.card_bij (fun u _ ↦ u ++ [1]) ?_ (fun _ _ _ _ h ↦ List.append_inj_left' h rfl)
    ?_).symm
  · intro u hu; obtain ⟨hul, huc, hua⟩ := mem_catalanAvoid21_iff.mp hu
    have hu_ne : u ≠ [] := by intro h; simp [h] at hul; omega
    have hlast_pos := (mem_Icc_of_isCatalanWord huc (List.getLast_mem hu_ne)).1
    have hcat1 := (isCatalanWord_concat_iff hu_ne 1).mpr ⟨huc, le_refl 1, by omega⟩
    have hav1 : AvoidsVincular21 2 1 2 (u ++ [1]) := by
      rw [avoidsVincular21_212_iff_descentTopsWithLast hcat1]
      have hua' := (avoidsVincular21_212_iff_descentTopsWithLast huc).mp hua
      have hw_ne : u ++ [1] ≠ [] := by simp
      have hgl1 : (u ++ [1]).getLast hw_ne = 1 := by simp
      rw [descentTopsWithLast_eq_append_getLast hw_ne, hgl1, descentTops_concat hu_ne 1]
      rcases eq_or_lt_of_le hlast_pos with heq | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        simpa [← heq, descentTopsWithLast_eq_append_getLast hu_ne] using hua'
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
          ← descentTopsWithLast_eq_append_getLast hu_ne, List.pairwise_append]
        refine ⟨hua', by simp, fun z hz y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]; rw [descentTopsWithLast_eq_append_getLast hu_ne] at hz hua'
        rcases List.mem_append.mp hz with hz' | hlast_z
        · have := (List.pairwise_append.mp hua').2.2 z hz' (u.getLast hu_ne) (by simp)
          exact gt_iff_lt.mpr (by omega)
        · rw [List.mem_singleton.mp hlast_z]; exact hlt
    exact mem_catalanAvoid21_212_last_iff.mpr ⟨by simp [hul]; omega, hcat1, hav1, by simp⟩
  · intro w hw; obtain ⟨hlen, hcat, hav, hlast⟩ := mem_catalanAvoid21_212_last_iff.mp hw
    have hw_ne : w ≠ [] := by intro h; simp [h] at hlen; omega
    have h1_eq : w.getLast hw_ne = 1 :=
      Option.some.inj (List.getLast?_eq_some_getLast hw_ne ▸ hlast)
    set u := w.dropLast; have hsplit : u ++ [1] = w := h1_eq ▸ List.dropLast_append_getLast hw_ne
    have hu_len : u.length = n - 1 := by simp [u, hlen]
    have hu_ne : u ≠ [] := by intro h; simp [h] at hu_len; omega
    rw [← hsplit] at hcat hav
    exact ⟨u, mem_catalanAvoid21_iff.mpr
      ⟨hu_len, (isCatalanWord_concat_iff hu_ne 1).mp hcat |>.1, avoidsVincular21_prefix hav⟩,
      hsplit⟩

/-- Additive form of the `21-2` recurrence (`n ≥ 2`, `2 ≤ a ≤ n`), together with the combinatorial
subtraction bound `≤ u_{n-1}(a - 1)`. -/
theorem u212_add_subSum_eq {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    let subSum := ∑ j ∈ Finset.Icc 1 (a - 1),
      ∑ m ∈ Finset.Icc (j + 1) (n - a), Nat.choose (m - 2) (j - 1) * u212 (n - m) a
    subSum ≤ u212 (n - 1) (a - 1) ∧
      u212 n a + subSum = ∑ j ∈ Finset.Icc (a - 1) (n - 1), u212 (n - 1) j := by
  intro subSum
  let S := (catalanAvoid21_212_last (n - 1) (a - 1)).filter fun τ ↦
    ∃ hne : descentTops τ ≠ [], (descentTops τ).getLast hne = a
  have hS_card : S.card = subSum := by
    have hdecomp := card_rightmostDescentTop_decomp (P := AvoidsVincular21 2 1 2)
      (L := n - 1) (c := a - 1) (d := a) (by omega) (by omega)
      (fun _ hav ↦ avoidsVincular21_prefix hav)
      (fun hα_ne hα_cat hα_av hα_last hw_cat hdtl_eq ↦ by
        rw [avoidsVincular21_212_iff_descentTopsWithLast hw_cat, hdtl_eq, List.pairwise_append]
        have hα_p := (avoidsVincular21_212_iff_descentTopsWithLast hα_cat).mp hα_av
        refine ⟨hα_p, by simp, fun z hz y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]
        rw [descentTopsWithLast_eq_append_getLast hα_ne, hα_last] at hz hα_p
        rcases List.mem_append.mp hz with hz' | hz_last
        · have := (List.pairwise_append.mp hα_p).2.2 z hz' a (by simp)
          exact gt_iff_lt.mpr (by omega)
        · rw [List.mem_singleton.mp hz_last]; exact gt_iff_lt.mpr (by omega))
    dsimp only at hdecomp
    have heq_S : (((catalanWords (n - 1)).filter (AvoidsVincular21 2 1 2)).filter
        fun w ↦ w.getLast? = some (a - 1)) = catalanAvoid21_212_last (n - 1) (a - 1) := rfl
    rw [heq_S, show n - 1 + 1 - a = n - a by omega] at hdecomp; rw [hdecomp]
    refine Finset.sum_bij (fun b _ ↦ a - b) (fun b hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by rw [Finset.mem_Icc] at hb₁ hb₂; omega)
      (fun j hj ↦ ⟨a - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩) fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rw [show a - 1 + 2 - b = (a - b) + 1 by omega, show a - 1 - b = a - b - 1 by omega]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show n - 1 + 1 - m = n - m by omega]; rfl
  have hpart := card_snoc_partition_sub (P := AvoidsVincular21 2 1 2) hn ha2 han
    avoidsVincular21_prefix S (Finset.filter_subset _ _)
    (fun {ρ b} hρ hb_lo hb_hi ↦ by
      have hρ' : ρ ∈ catalanAvoid21_212_last (n - 1) b := hρ
      obtain ⟨_, hρ_cat, hρ_av, hρ_last⟩ := mem_catalanAvoid21_212_last_iff.mp hρ'
      have hρ_ne : ρ ≠ [] := by intro h; simp [h] at hρ_last
      have hρ_lval : ρ.getLast hρ_ne = b :=
        Option.some.inj ((List.getLast?_eq_some_getLast hρ_ne).symm.trans hρ_last)
      have hw_cat : IsCatalanWord (ρ ++ [a]) :=
        (isCatalanWord_concat_iff hρ_ne a).mpr ⟨hρ_cat, by omega, by omega⟩
      have hρ_p := (avoidsVincular21_212_iff_descentTopsWithLast hρ_cat).mp hρ_av
      have hw_ne : ρ ++ [a] ≠ [] := by simp
      have hgl_a : (ρ ++ [a]).getLast hw_ne = a := by simp
      rw [avoidsVincular21_212_iff_descentTopsWithLast hw_cat,
        descentTopsWithLast_eq_append_getLast hw_ne, hgl_a, descentTops_concat hρ_ne a, hρ_lval]
      rcases eq_or_lt_of_le hb_lo with rfl | hb_gt
      · simp only [show ¬ (a < a - 1) by omega, ↓reduceIte, forall_const, S, Finset.mem_filter,
          hρ', true_and, not_exists]
        rw [descentTopsWithLast_eq_append_getLast hρ_ne, hρ_lval, List.pairwise_append] at hρ_p
        rw [List.pairwise_append]
        refine ⟨fun ⟨_, _, hgt⟩ hne hlast ↦ ?_, fun hno ↦ ⟨hρ_p.1, by simp, fun z hz y hy ↦ ?_⟩⟩
        · have : a > a := hgt a (hlast ▸ List.getLast_mem hne) a (by simp); omega
        · rw [List.mem_singleton.mp hy]
          have hdt_ne : descentTops ρ ≠ [] := List.ne_nil_of_mem hz
          have hz_ge_last : (descentTops ρ).getLast hdt_ne ≤ z := by
            rw [List.getLast_eq_getElem]; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
            · simp [heq]
            · exact le_of_lt (List.pairwise_iff_getElem.mp hρ_p.1 _ _ hidx (by omega) hlt)
          have hlast_gt : (descentTops ρ).getLast hdt_ne > a - 1 :=
            hρ_p.2.2 _ (List.getLast_mem hdt_ne) (a - 1) (by simp)
          have hne_a := hno hdt_ne; exact gt_iff_lt.mpr (by omega)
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
          · have := (List.pairwise_append.mp hρ_p).2.2 z hz' b (by simp)
            exact gt_iff_lt.mpr (by omega)
          · rw [List.mem_singleton.mp hzb]; exact hb_gt_a)
  dsimp only at hpart; rwa [← hS_card]

/-- Subtraction bound for `u_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem u212_sub_le {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    ∑ j ∈ Finset.Icc 1 (a - 1),
        ∑ m ∈ Finset.Icc (j + 1) (n - a), Nat.choose (m - 2) (j - 1) * u212 (n - m) a ≤
      u212 (n - 1) (a - 1) :=
  (u212_add_subSum_eq hn ha2 han).1

/-- Exact `ℕ` recurrence for `u_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem u212_rec_nat {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    u212 n a =
      (∑ j ∈ Finset.Icc (a - 1) (n - 1), u212 (n - 1) j) -
        ∑ j ∈ Finset.Icc 1 (a - 1),
          ∑ m ∈ Finset.Icc (j + 1) (n - a), Nat.choose (m - 2) (j - 1) * u212 (n - m) a := by
  have h := (u212_add_subSum_eq hn ha2 han).2; omega

/-- Exact `ℤ` recurrence for `u_n(a)` (`n ≥ 2`, `2 ≤ a ≤ n`). -/
theorem u212_rec_int {n a : ℕ} (hn : 2 ≤ n) (ha2 : 2 ≤ a) (han : a ≤ n) :
    (u212 n a : ℤ) =
      (∑ j ∈ Finset.Icc (a - 1) (n - 1), (u212 (n - 1) j : ℤ)) -
        ∑ j ∈ Finset.Icc 1 (a - 1),
          ∑ m ∈ Finset.Icc (j + 1) (n - a),
            (Nat.choose (m - 2) (j - 1) : ℤ) * (u212 (n - m) a : ℤ) := by
  have hz : (u212 n a : ℤ) + ∑ j ∈ Finset.Icc 1 (a - 1),
      ∑ m ∈ Finset.Icc (j + 1) (n - a),
        (Nat.choose (m - 2) (j - 1) : ℤ) * (u212 (n - m) a : ℤ) =
      ∑ j ∈ Finset.Icc (a - 1) (n - 1), (u212 (n - 1) j : ℤ) := by
    exact_mod_cast (u212_add_subSum_eq hn ha2 han).2
  linarith

/-- Initial counting values `c_n(21-2)` for `1 ≤ n ≤ 5` (`1, 2, 5, 13, 35`). -/
theorem c21_212_initial_values :
    [c21 2 1 2 1, c21 2 1 2 2, c21 2 1 2 3, c21 2 1 2 4, c21 2 1 2 5] = [1, 2, 5, 13, 35] := by
  decide

/-! ### Functional equation and generating function for `21-2` -/

/-- Bivariate generating function `u(t; x) = ∑_{n ≥ 1} (∑_{a=1}^n u_n(a) x^{a-1}) t^n`. -/
noncomputable def u212Bivar (t x : ℝ) : ℝ := bivarGF u212 t x

theorem u212Bivar_def (t x : ℝ) :
    u212Bivar t x =
      ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1),
        (u212 (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1) := by
  unfold u212Bivar; exact bivarGF_def u212 t x

/-- Absolute convergence and geometric bound for `u212Bivar t x` on `|t| < 1 / 16`,
`|x| ≤ 3 / 2`. -/
theorem summable_u212Bivar {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) :
    Summable (fun n : ℕ ↦
      ‖(∑ a ∈ Finset.Icc 1 (n + 1), (u212 (n + 1) a : ℝ) * x ^ (a - 1)) * t ^ (n + 1)‖) ∧
      |u212Bivar t x| ≤ ∑' n : ℕ, (6 * |t|) ^ (n + 1) :=
  summable_bivarGF (fun {n} hn ↦ by rw [← c21_212_eq_sum_u212 hn]; exact c21_le_four_pow ..) ht hx

/-- Specializing `x = 1` in `u212Bivar` recovers the ordinary GF of `c_n(21-2)`. -/
theorem u212Bivar_one_eq_evalAt {t : ℝ} (ht : |t| < 1 / 16) :
    u212Bivar t 1 = evalAt (catalanAvoid21Series ℚ 2 1 2) t := by
  rw [u212Bivar_def, ← (hasSum_catalanAvoid21Series_real 2 1 2 (by linarith)).tsum_eq]
  congr 1; ext n; simp [← Nat.cast_sum, ← c21_212_eq_sum_u212 (by omega : 1 ≤ n + 1)]

/-- Functional equation for `u(t; x)` on `|t| < 1 / 16`, `|x| ≤ 3 / 2`, `x ≠ 1`. -/
theorem u212Bivar_func_eq {t x : ℝ} (ht : |t| < 1 / 16) (hx : |x| ≤ 3 / 2) (hx1 : x ≠ 1) :
    (1 + x ^ 2 * t / (1 - x) + t ^ 2 / (1 - 2 * t)) * u212Bivar t x =
      t + t / (1 - x) * u212Bivar t 1 + t ^ 2 / (1 - 2 * t) * u212Bivar t (x * t / (1 - t)) := by
  have hfe := bivar_func_eq_of_rec (f := u212) (δ := 0) (Nat.zero_le 1)
    (fun h ↦ u212_eq_zero_of_lt h)
    (fun {n} hn ↦ by rw [← c21_212_eq_sum_u212 hn]; exact c21_le_four_pow ..)
    u212_one_one (fun hn ↦ u212_one_right hn) (fun hn ha2 han ↦ by
      simpa using u212_rec_int hn ha2 han) ht hx hx1
  dsimp only at hfe; simpa [u212Bivar] using hfe

/-- Kernel root `x(t) = (1 - t) / (1 - 2 * t)` for the `21-2` functional equation. -/
noncomputable def x212 (t : ℝ) : ℝ := (1 - t) / (1 - 2 * t)

theorem x212_def (t : ℝ) : x212 t = (1 - t) / (1 - 2 * t) := by unfold x212; rfl

/-- Kernel factor `k(t; x) = 1 + x^2 t / (1 - x) + t^2 / (1 - 2t)` for `21-2`. -/
noncomputable def k212 (t x : ℝ) : ℝ := 1 + x ^ 2 * t / (1 - x) + t ^ 2 / (1 - 2 * t)

theorem k212_def (t x : ℝ) : k212 t x = 1 + x ^ 2 * t / (1 - x) + t ^ 2 / (1 - 2 * t) := by
  unfold k212; rfl

private lemma Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext; simp; omega

private lemma x212_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    1 < x212 t ∧ x212 t < 15 / 14 ∧ 1 - x212 t < 0 ∧ x212 t * t / (1 - t) < 1 / 14 := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have hx1 : 1 < x212 t := by rw [x212_def, one_lt_div h2t]; linarith [ht.1]
  have hx15 : x212 t < 15 / 14 := by
    rw [x212_def, div_lt_div_iff₀ h2t (by norm_num)]; linarith [ht.2]
  have hm : x212 t * t / (1 - t) = t / (1 - 2 * t) := by
    rw [x212_def]; field_simp [h1t.ne', h2t.ne']
  exact ⟨hx1, hx15, by linarith, by rw [hm, div_lt_div_iff₀ h2t (by norm_num)]; linarith [ht.2]⟩

private lemma k212_x212_eq_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    k212 t (x212 t) = 0 := by
  have h2t : 1 - 2 * t ≠ 0 := by linarith [ht.1, ht.2]
  have h1x : 1 - x212 t = -t / (1 - 2 * t) := by rw [x212_def, one_sub_div h2t]; ring
  have hterm : x212 t ^ 2 * t / (1 - x212 t) = -(1 - t) ^ 2 / (1 - 2 * t) := by
    rw [h1x, x212_def, div_eq_iff (div_ne_zero (neg_ne_zero.mpr ht.1.ne') h2t)]; field_simp [h2t]
  apply mul_left_cancel₀ h2t
  rw [k212_def, hterm, mul_add, mul_add, mul_div_cancel₀ _ h2t, mul_div_cancel₀ _ h2t, mul_zero]
  ring

private lemma k212_iter_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) {i : ℕ} (hi : 1 ≤ i) :
    let den1 := (1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i
    let den2 := (1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1)
    0 < den1 ∧ 0 < den2 ∧ 1 - x212 t * (t / (1 - t)) ^ i ≠ 0 ∧
      k212 t (x212 t * (t / (1 - t)) ^ i) =
        den2 / ((1 - t) ^ (i : ℤ) * (1 - 2 * t) * den1) * (1 - t) ^ 2 := by
  intro den1 den2
  have ht0 := ht.1; have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have h1ti : (1 - t) ^ i ≠ 0 := pow_ne_zero i h1t.ne'
  let D : ℝ := (1 - 2 * t) * (1 - t) ^ i; have hD_pos : 0 < D := mul_pos h2t (pow_pos h1t i)
  have hq : (t / (1 - t)) ^ i ≤ t / (1 - t) :=
    pow_le_of_le_one (div_nonneg ht0.le h1t.le) ((div_lt_one h1t).mpr (by linarith)).le (by omega)
  have hpow_lt : t ^ i < D := calc
    t ^ i = (1 - t) ^ i * (t / (1 - t)) ^ i := by rw [div_pow, mul_div_cancel₀ _ h1ti]
    _ ≤ (1 - t) ^ i * (t / (1 - t)) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ < (1 - t) ^ i * (1 - 2 * t) := mul_lt_mul_of_pos_left
        (show t / (1 - t) < 1 - 2 * t from (div_lt_iff₀ h1t).mpr (by nlinarith [ht.2]))
        (pow_pos h1t i)
    _ = D := mul_comm _ _
  have hden1_pos : 0 < den1 := by
    have h1 := mul_lt_mul_of_pos_left hpow_lt h1t
    have h2 := mul_le_of_le_one_left hD_pos.le (by linarith : 1 - t ≤ 1)
    dsimp only [den1, D] at *; linarith
  have hden2_pos : 0 < den2 := by
    have hs : (1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) = (1 - t) ^ i * den1 :=
      by dsimp only [den1]; rw [two_mul, pow_add, pow_succ']; ring
    dsimp only [den2]; linarith [mul_pos (pow_pos h1t i) hden1_pos, pow_pos ht0 (2 * i + 1)]
  have hxi : x212 t * (t / (1 - t)) ^ i = (1 - t) * t ^ i / D := by
    dsimp only [D]; rw [x212_def, div_pow]; field_simp [h2t.ne', h1ti]
  have h1xi : 1 - x212 t * (t / (1 - t)) ^ i = den1 / D := by rw [hxi, one_sub_div hD_pos.ne']
  refine ⟨hden1_pos, hden2_pos, h1xi ▸ div_ne_zero hden1_pos.ne' hD_pos.ne', ?_⟩
  have hne : (1 - t) ^ i * (1 - 2 * t) * den1 ≠ 0 := by positivity
  have hmid : (x212 t * (t / (1 - t)) ^ i) ^ 2 * t / (1 - x212 t * (t / (1 - t)) ^ i) =
      t ^ (2 * i + 1) / ((1 - t) ^ i * (1 - 2 * t) * den1) * (1 - t) ^ 2 := by
    rw [h1xi, hxi]
    dsimp only [D]
    have hDne : (1 - 2 * t) * (1 - t) ^ i ≠ 0 := by positivity
    field_simp [hDne, hden1_pos.ne', hne]
    rw [pow_succ' t (2 * i), show t ^ (2 * i) = (t ^ i) ^ 2 by rw [← pow_mul, mul_comm i 2]]
  have hbase : 1 + t ^ 2 / (1 - 2 * t) =
      ((1 - t) ^ i * den1) / ((1 - t) ^ i * (1 - 2 * t) * den1) * (1 - t) ^ 2 := by
    rw [one_add_div h2t.ne', div_mul_eq_mul_div, div_eq_div_iff h2t.ne' hne]; ring
  rw [k212_def, add_right_comm, hbase, hmid, zpow_natCast, ← add_mul, ← add_div]
  congr 2; dsimp only [den2, den1]; rw [two_mul, pow_add, pow_succ']; ring

private lemma k212_iter_ge_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ k212 t (x212 t * (t / (1 - t)) ^ i) := by
  have ht0 := ht.1; have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have h1 : x212 t * (t / (1 - t)) < 1 / 14 := by rw [← mul_div_assoc]; exact (x212_bounds ht).2.2.2
  have hpow : (t / (1 - t)) ^ i ≤ t / (1 - t) :=
    pow_le_of_le_one (div_nonneg ht0.le h1t.le) ((div_lt_one h1t).mpr (by linarith)).le (by omega)
  have hxi_lt1 : x212 t * (t / (1 - t)) ^ i < 1 :=
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ x212 t by rw [x212_def]; positivity)).trans_lt
      (by linarith)
  rw [k212_def]
  have hp : 0 ≤ (x212 t * (t / (1 - t)) ^ i) ^ 2 * t / (1 - x212 t * (t / (1 - t)) ^ i) :=
    div_nonneg (mul_nonneg (sq_nonneg _) ht0.le) (by linarith)
  linarith [div_nonneg (sq_nonneg t) h2t.le]

private lemma choose_succ_two_diff (j : ℕ) :
    (Nat.choose (j + 1) 2 : ℤ) - (Nat.choose j 2 : ℤ) = j := by
  cases j with | zero => simp | succ j =>
    rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right]; push_cast; omega

private lemma choose_succ_two_add (j : ℕ) :
    Nat.choose (j + 2) 2 = Nat.choose (j + 1) 2 + (j + 1) := by
  rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right, add_comm]

private lemma prod_k212_eval {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) (j : ℕ) :
    (1 - 2 * t) ^ j * ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i) =
      (∏ i ∈ Finset.Icc 1 j,
          ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1))) /
        ((1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 2 * (j : ℤ)) *
          ∏ i ∈ Finset.Icc 1 j, ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) := by
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.1, ht.2]
  have h2t : (1 - 2 * t : ℝ) ≠ 0 := by linarith [ht.1, ht.2]
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hc1, _, _, hk⟩ := k212_iter_eq ht (i := j + 1) (by omega)
    have hp1 : ∏ i ∈ Finset.Icc 1 j, ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ (k212_iter_eq ht (Finset.mem_Icc.mp hi).1).1.ne'
    have hzpow : (1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (1 - t) ^ 2 =
        (1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 2 * (j : ℤ)) * (1 - t) ^ ((j + 1 : ℕ) : ℤ) := by
      have hch : (Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) =
          ((Nat.choose (j + 1) 2 : ℤ) - 2 * (j : ℤ)) + ((j + 1 : ℕ) : ℤ) - 2 := by
        have := choose_succ_two_diff (j + 1); push_cast at this ⊢; linarith
      rw [hch, ← zpow_natCast (1 - t) 2, ← zpow_add₀ h1t, ← zpow_add₀ h1t]; congr 1; ring
    rw [Icc_one_succ j, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), pow_succ,
      show (1 - 2 * t) ^ j * (1 - 2 * t) * (k212 t (x212 t * (t / (1 - t)) ^ (j + 1)) *
        ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i)) =
        ((1 - 2 * t) * k212 t (x212 t * (t / (1 - t)) ^ (j + 1))) *
          ((1 - 2 * t) ^ j * ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i)) by ring,
      ih, hk]
    have hd1 := zpow_ne_zero ((Nat.choose (j + 1) 2 : ℤ) - 2 * (j : ℤ)) h1t
    have hd2 := zpow_ne_zero ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) h1t
    have hj1 := zpow_ne_zero ((j + 1 : ℕ) : ℤ) h1t
    field_simp [h2t, hj1, hc1.ne', hd1, hp1, h1t, hd2]
    rw [show j + 1 + 1 = j + 2 from rfl]
    calc _ = (∏ x ∈ Finset.Icc 1 j, ((1 - 2 * t) * (1 - t) ^ (2 * x) - t ^ x * (1 - t) ^ (x + 1) +
            t ^ (2 * x + 1))) *
          ((1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (1 - t) ^ 2) := by ring
      _ = _ := by rw [hzpow]; ring

/-- Convergent real generating function for `21-2`-avoiding Catalan words on
`t ∈ Set.Ioo (0 : ℝ) (1 / 16)`. Uses integer `zpow` exponents `(1 - t) ^ ((C(j - 1, 2) : ℤ) - 1)`
and `(1 - t) ^ ((C(j, 2) : ℤ) - 1)` so `j = 1, 2` yield the exact negative exponent `-1`. -/
theorem c21_212_real_gf_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    let numTerm : ℕ → ℝ := fun j ↦
      (t ^ (2 * j + 3) * (1 - t) ^ ((Nat.choose j 2 : ℤ) - 1) *
        ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) /
        ∏ i ∈ Finset.Icc 1 (j + 1),
          ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1))
    let denTerm : ℕ → ℝ := fun j ↦
      (t ^ (2 * j + 3) * (1 - 2 * t) * (1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 1) *
        ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) /
        (((1 - 2 * t) * (1 - t) ^ j - t ^ (j + 1)) *
          ∏ i ∈ Finset.Icc 1 (j + 1),
            ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1)))
    Summable numTerm ∧ Summable denTerm ∧ (1 - 2 * t - ∑' j : ℕ, denTerm j) ≠ 0 ∧
      (∑' n : ℕ, (c21 2 1 2 (n + 1) : ℝ) * t ^ (n + 1)) =
        (t + ∑' j : ℕ, numTerm j) / (1 - 2 * t - ∑' j : ℕ, denTerm j) := by
  intro numTerm denTerm
  have ht0 := ht.1; have ht_abs : |t| < 1 / 16 := by rw [abs_of_pos ht0]; exact ht.2
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h2t : 0 < 1 - 2 * t := by linarith [ht.2]
  have hx1_lt : x212 t * (t / (1 - t)) < 1 / 14 := by
    rw [← mul_div_assoc]; exact (x212_bounds ht).2.2.2
  have hxi_le1 : ∀ j, x212 t * (t / (1 - t)) ^ (j + 1) ≤ x212 t * (t / (1 - t)) := fun j ↦
    mul_le_mul_of_nonneg_left (pow_le_of_le_one (div_nonneg ht0.le h1t.le)
      ((div_lt_one h1t).mpr (by linarith [ht.2])).le (Nat.succ_ne_zero j)) (div_pos h1t h2t).le
  have hxi_bd : ∀ j, |x212 t * (t / (1 - t)) ^ (j + 1)| ≤ 3 / 2 := fun j ↦ by
    have hx_nn : 0 ≤ x212 t := by rw [x212_def]; positivity
    rw [abs_of_nonneg (mul_nonneg hx_nn (pow_nonneg (div_nonneg ht0.le h1t.le) _))]
    linarith [hxi_le1 j, hx1_lt]
  have hxi_ne : ∀ j, x212 t * (t / (1 - t)) ^ (j + 1) ≠ 1 := fun j ↦ by
    linarith [hxi_le1 j, hx1_lt]
  let F : ℕ → ℝ := fun j ↦ u212Bivar t (x212 t * (t / (1 - t)) ^ (j + 1))
  let K : ℕ → ℝ := fun j ↦ k212 t (x212 t * (t / (1 - t)) ^ (j + 1))
  let A : ℕ → ℝ := fun j ↦ t + t / (1 - x212 t * (t / (1 - t)) ^ (j + 1)) * u212Bivar t 1
  have hstep : ∀ j, K j * F j = A j + (t ^ 2 / (1 - 2 * t)) * F (j + 1) := fun j ↦ by
    have hmul : x212 t * (t / (1 - t)) ^ (j + 1) * t / (1 - t) =
        x212 t * (t / (1 - t)) ^ (j + 2) := by rw [pow_succ]; ring
    simpa only [F, K, A, k212_def, hmul] using u212Bivar_func_eq ht_abs (hxi_bd j) (hxi_ne j)
  have ht2_half : t ^ 2 / (1 - 2 * t) ≤ 1 / 2 := by rw [div_le_iff₀ h2t]; nlinarith [ht.2]
  have hIter := hasSum_iterated_linear_eq (K := K) (A := A) (B := fun _ ↦ t ^ 2 / (1 - 2 * t))
    (F := F) (C_F := ∑' n : ℕ, (6 * |t|) ^ (n + 1)) (r := 1 / 2) (by norm_num) (by norm_num)
    hstep (fun j ↦ k212_iter_ge_one ht (by omega))
    (fun _ ↦ by rw [abs_of_nonneg (div_nonneg (sq_nonneg t) h2t.le)]; exact ht2_half)
    (fun j ↦ (summable_u212Bivar ht_abs (hxi_bd j)).2)
  let cTerm : ℕ → ℝ := fun j ↦ t ^ (2 * j + 1) / ((1 - 2 * t) ^ j *
    ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i))
  let dTerm : ℕ → ℝ := fun j ↦ t ^ (2 * j + 1) / ((1 - 2 * t) ^ j *
    (1 - x212 t * (t / (1 - t)) ^ (j + 1)) *
      ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i))
  have hterm_eq : ∀ j, A j / K j * (∏ i ∈ Finset.range j, (t ^ 2 / (1 - 2 * t) / K i)) =
      cTerm j + u212Bivar t 1 * dTerm j := fun j ↦ by
    have hprod_id : ∏ i ∈ Finset.range j, (t ^ 2 / (1 - 2 * t) / K i) = (t ^ 2 / (1 - 2 * t)) ^ j /
        ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]; congr 1
      exact Finset.prod_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; simp; omega) (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩) fun _ _ ↦ rfl
    have hprod_ins : (∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i)) =
        K j * ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i) := by
      rw [Icc_one_succ j, Finset.prod_insert (by simp)]
    have hKj : K j ≠ 0 := by linarith [k212_iter_ge_one ht (i := j + 1) (by omega)]
    have hpj : ∏ i ∈ Finset.Icc 1 j, k212 t (x212 t * (t / (1 - t)) ^ i) ≠ 0 := (lt_of_lt_of_le
      zero_lt_one (Finset.one_le_prod₀ fun i hi ↦ k212_iter_ge_one ht (Finset.mem_Icc.mp hi).1)).ne'
    have h1x_ne' : 1 - x212 t * (t / (1 - t)) ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (hxi_ne j).symm
    rw [hprod_id, div_pow, ← pow_mul]; dsimp only [K, A, cTerm, dTerm] at hprod_ins hKj ⊢
    rw [hprod_ins, pow_succ' t (2 * j)]; field_simp [hKj, hpj, h1x_ne', pow_ne_zero j h2t.ne']
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hp_ge : ∀ j, 1 ≤ ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i) := fun j ↦
    Finset.one_le_prod₀ fun i hi ↦ k212_iter_ge_one ht (Finset.mem_Icc.mp hi).1
  have hc_le : ∀ j, 0 ≤ cTerm j ∧ cTerm j ≤ t * (1 / 2 : ℝ) ^ j := fun j ↦
    ⟨by have := hp_ge j; dsimp only [cTerm]; positivity,
      (div_le_div_of_nonneg_left (pow_nonneg ht0.le _) (by positivity)
        (mul_le_mul_of_nonneg_left (hp_ge j) (pow_nonneg h2t.le j))).trans
        (by rw [mul_one, show t ^ (2 * j + 1) / (1 - 2 * t) ^ j = t * (t ^ 2 / (1 - 2 * t)) ^ j
              by rw [div_pow, ← pow_mul, mul_comm 2 j, pow_succ']; ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht2_half j) ht0.le)⟩
  have hd_le : ∀ j, 0 ≤ dTerm j ∧ dTerm j ≤ 15 * t * (1 / 2 : ℝ) ^ j := fun j ↦ by
    have h1xi : 1 / 15 ≤ 1 - x212 t * (t / (1 - t)) ^ (j + 1) := by linarith [hxi_le1 j, hx1_lt]
    refine ⟨by have := hp_ge j; dsimp only [dTerm]; positivity,
      (div_le_div_of_nonneg_left (pow_nonneg ht0.le _) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left h1xi (pow_nonneg h2t.le j))
          (hp_ge j) (by norm_num) (by positivity))).trans
        (by rw [mul_one, show t ^ (2 * j + 1) / ((1 - 2 * t) ^ j * (1 / 15)) =
              15 * t * (t ^ 2 / (1 - 2 * t)) ^ j
              by rw [div_pow, ← pow_mul, mul_comm 2 j, pow_succ']; ring]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) ht2_half j) (by positivity))⟩
  have hc_sum : Summable cTerm := Summable.of_norm_bounded (hgeom.mul_left t) fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc_le j).1]; exact (hc_le j).2
  have hd_sum : Summable dTerm := Summable.of_norm_bounded (hgeom.mul_left (15 * t)) fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_le j).1]; exact (hd_le j).2
  have hF0_eq : u212Bivar t (x212 t * t / (1 - t)) =
      ∑' j : ℕ, cTerm j + u212Bivar t 1 * ∑' j : ℕ, dTerm j := by
    have hF0 : F 0 = u212Bivar t (x212 t * t / (1 - t)) := by simp [F, pow_one, mul_div_assoc]
    simp_rw [hterm_eq] at hIter
    exact hF0.symm.trans (hIter.unique (hc_sum.hasSum.add (hd_sum.hasSum.mul_left _)))
  have hu0 := u212Bivar_func_eq ht_abs (by
    have := (x212_bounds ht).1; have := (x212_bounds ht).2.1
    rw [abs_of_pos (by linarith)]; linarith) (x212_bounds ht).1.ne'
  rw [show 1 + x212 t ^ 2 * t / (1 - x212 t) + t ^ 2 / (1 - 2 * t) = k212 t (x212 t) from rfl,
    k212_x212_eq_zero ht, zero_mul] at hu0
  have hx212_sub : x212 t - 1 = t / (1 - 2 * t) := by
    rw [x212_def, eq_div_iff h2t.ne', sub_mul, one_mul, div_mul_cancel₀ _ h2t.ne']; ring
  have h1x_ne : 1 - x212 t ≠ 0 := (x212_bounds ht).2.2.1.ne
  have hu1_at_x212 : u212Bivar t 1 = (x212 t - 1) +
      (x212 t - 1) * (t / (1 - 2 * t)) * u212Bivar t (x212 t * t / (1 - t)) := by
    have h0 := congr_arg ((1 - x212 t) / t * ·) hu0.symm; rw [mul_zero] at h0
    have h1 : (1 - x212 t) / t * (t + t / (1 - x212 t) * u212Bivar t 1 +
        t ^ 2 / (1 - 2 * t) * u212Bivar t (x212 t * t / (1 - t))) = (1 - x212 t) + u212Bivar t 1 -
          (x212 t - 1) * (t / (1 - 2 * t)) * u212Bivar t (x212 t * t / (1 - t)) := by
      field_simp [ht0.ne', h1x_ne, h2t.ne']; ring
    linarith [h0, h1]
  have hprod_k_rew : ∀ j, (1 - 2 * t) ^ j *
      ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i) =
      (∏ i ∈ Finset.Icc 1 (j + 1),
        ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1))) /
      ((1 - 2 * t) * (1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) *
        ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) := fun j ↦ by
    have hmul := congr_arg (· / (1 - 2 * t)) (prod_k212_eval ht (j + 1))
    rw [pow_succ', mul_assoc (1 - 2 * t), mul_div_cancel_left₀ _ h2t.ne'] at hmul
    rw [hmul, div_div]; congr 1; ring
  have hden2_ne : ∀ j, ∏ i ∈ Finset.Icc 1 (j + 1),
      ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1)) ≠ 0 :=
    fun j ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦
      (k212_iter_eq ht (Finset.mem_Icc.mp hi).1).2.1.ne'
  have hnum_eq : ∀ j, numTerm j =
      (1 - 2 * t) * ((x212 t - 1) * (t / (1 - 2 * t)) * cTerm j) := fun j ↦ by
    dsimp only [numTerm, cTerm]; rw [hx212_sub, hprod_k_rew j]
    have hzpow_rel : (1 - t) ^ ((Nat.choose j 2 : ℤ) - 1) =
        (1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
      congr 1; have h1 := choose_succ_two_diff j; have h2 := choose_succ_two_diff (j + 1)
      push_cast at h1 h2 ⊢; linarith
    rw [hzpow_rel, show t ^ (2 * j + 3) = t * t * t ^ (2 * j + 1) by rw [pow_add, pow_add]; ring,
      div_div_eq_mul_div]; field_simp [hden2_ne j, h2t.ne', (by linarith : 1 - t * 2 ≠ 0)]
  have hden_eq : ∀ j, denTerm j =
      (1 - 2 * t) * ((x212 t - 1) * (t / (1 - 2 * t)) * dTerm j) := fun j ↦ by
    dsimp only [denTerm, dTerm]
    rw [hx212_sub, show (1 - 2 * t) ^ j * (1 - x212 t * (t / (1 - t)) ^ (j + 1)) *
        ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i) =
        (1 - x212 t * (t / (1 - t)) ^ (j + 1)) *
          ((1 - 2 * t) ^ j * ∏ i ∈ Finset.Icc 1 (j + 1), k212 t (x212 t * (t / (1 - t)) ^ i))
        by ring, hprod_k_rew j]
    have hden1 : ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ (k212_iter_eq ht (Finset.mem_Icc.mp hi).1).1.ne'
    have h1xi_rel : (1 - 2 * t) * (1 - t) ^ (j + 1) * (1 - x212 t * (t / (1 - t)) ^ (j + 1)) =
        (1 - t) * ((1 - 2 * t) * (1 - t) ^ j - t ^ (j + 1)) := by
      rw [x212_def, div_pow, pow_succ (1 - t) j]
      field_simp [h2t.ne', pow_ne_zero (j + 1) h1t.ne', pow_ne_zero j h1t.ne']
    have hdenom_pos : 0 < (1 - 2 * t) * (1 - t) ^ j - t ^ (j + 1) := by
      have h1xi_pos : 0 < 1 - x212 t * (t / (1 - t)) ^ (j + 1) := by linarith [hxi_le1 j, hx1_lt]
      have hlhs : 0 < (1 - 2 * t) * (1 - t) ^ (j + 1) * (1 - x212 t * (t / (1 - t)) ^ (j + 1)) :=
        by positivity
      rw [h1xi_rel] at hlhs; exact pos_of_mul_pos_right hlhs h1t.le
    have hzpow_rel : (1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 1) * (1 - t) =
        (1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) * (1 - t) ^ (j + 1) := by
      rw [← zpow_natCast (1 - t) (j + 1), ← zpow_add₀ h1t.ne', ← zpow_add_one₀ h1t.ne']; congr 1
      have h2 := choose_succ_two_diff (j + 1); push_cast at h2 ⊢; linarith
    have h1xj_eq : 1 - x212 t * (t / (1 - t)) ^ (j + 1) =
        (1 - t) * ((1 - 2 * t) * (1 - t) ^ j - t ^ (j + 1)) /
          ((1 - 2 * t) * (1 - t) ^ (j + 1)) := eq_div_of_mul_eq (by positivity) (by linarith)
    have h1t_rel' : (1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 1) =
        (1 - t) ^ ((Nat.choose (j + 2) 2 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) *
          (1 - t) ^ (j + 1) / (1 - t) := by rw [← hzpow_rel, mul_div_cancel_right₀ _ h1t.ne']
    rw [h1xj_eq, h1t_rel', show t ^ (2 * j + 3) = t * t * t ^ (2 * j + 1) by
      rw [pow_add, pow_add]; ring]
    field_simp [h1t.ne', h2t.ne', (by linarith : 1 - t * 2 ≠ 0), hden2_ne j, hden1,
      hdenom_pos.ne', zpow_ne_zero _ h1t.ne', pow_ne_zero (j + 1) h1t.ne']
  have hnum_sum : Summable numTerm := by
    simpa [← hnum_eq] using
      (hc_sum.mul_left ((x212 t - 1) * (t / (1 - 2 * t)))).mul_left (1 - 2 * t)
  have hden_sum : Summable denTerm := by
    simpa [← hden_eq] using
      (hd_sum.mul_left ((x212 t - 1) * (t / (1 - 2 * t)))).mul_left (1 - 2 * t)
  have hlin : (1 - (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, dTerm j) * u212Bivar t 1 =
      (x212 t - 1) + (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, cTerm j := by
    linear_combination hu1_at_x212 + ((x212 t - 1) * (t / (1 - 2 * t))) * hF0_eq
  have hcoeff_pos : 0 < 1 - (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, dTerm j := by
    have htsum_le : ∑' j : ℕ, dTerm j ≤ 30 * t :=
      (hd_sum.tsum_le_tsum (fun j ↦ (hd_le j).2) (hgeom.mul_left (15 * t))).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
    have hx_bd : (x212 t - 1) * (t / (1 - 2 * t)) < 1 / 100 := by
      rw [hx212_sub, ← sq, div_pow, div_lt_iff₀ (sq_pos_of_pos h2t)]; nlinarith [ht.2]
    nlinarith [mul_le_mul hx_bd.le htsum_le (tsum_nonneg fun j ↦ (hd_le j).1) (by positivity)]
  have hden_outer_eq : 1 - 2 * t - ∑' j : ℕ, denTerm j =
      (1 - 2 * t) * (1 - (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, dTerm j) := by
    rw [tsum_congr hden_eq, tsum_mul_left, tsum_mul_left]; ring
  have hnum_outer_eq : t + ∑' j : ℕ, numTerm j =
      (1 - 2 * t) * ((x212 t - 1) + (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, cTerm j) := by
    rw [tsum_congr hnum_eq, tsum_mul_left, tsum_mul_left, hx212_sub, mul_add]
    congr 1; exact (mul_div_cancel₀ t h2t.ne').symm
  have hsol : u212Bivar t 1 =
      ((x212 t - 1) + (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, cTerm j) /
        (1 - (x212 t - 1) * (t / (1 - 2 * t)) * ∑' j : ℕ, dTerm j) := by
    rw [mul_comm] at hlin; exact eq_div_of_mul_eq hcoeff_pos.ne' hlin
  refine ⟨hnum_sum, hden_sum, (hden_outer_eq ▸ mul_pos h2t hcoeff_pos).ne', ?_⟩
  rw [(hasSum_catalanAvoid21Series_real 2 1 2
    (by rw [abs_of_pos ht.1]; linarith [ht.2])).tsum_eq,
    ← u212Bivar_one_eq_evalAt ht_abs, hnum_outer_eq, hden_outer_eq, hsol,
    div_eq_div_iff hcoeff_pos.ne' (mul_ne_zero h2t.ne' hcoeff_pos.ne')]; ring

theorem summable_of_order_ge_linear {f : ℕ → ℚ⟦X⟧} {c : ℕ} (hc : 1 ≤ c)
    (hord : ∀ j : ℕ, ((c * j + 1 : ℕ) : ℕ∞) ≤ (f j).order) : Summable f :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℚ
    (ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr
      ⟨n + 1, fun j hj ↦ lt_of_lt_of_le (by exact_mod_cast (by nlinarith : n < c * j + 1))
        (hord j)⟩)

theorem constantCoeff_tsum_of_order {f : ℕ → ℚ⟦X⟧} (hf : Summable f)
    (h0 : ∀ j : ℕ, PowerSeries.constantCoeff (f j) = 0) :
    PowerSeries.constantCoeff (∑' j : ℕ, f j) = 0 := by
  have hc : HasSum (fun j ↦ PowerSeries.constantCoeff (f j))
      (PowerSeries.constantCoeff (∑' j, f j)) := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
      (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hf.hasSum 0
  simp_rw [h0] at hc; exact hc.unique hasSum_zero

theorem seriesNorm_tsum_le {G : ℕ → ℚ⟦X⟧} {F : ℚ⟦X⟧} {t : ℝ} {B : ℕ → ℝ}
    (hformal : HasSum G F) (hG : ∀ j, AbsSummableAt (G j) t)
    (hBd : ∀ j, seriesNorm (G j) t ≤ B j) (hB : Summable B) :
    AbsSummableAt F t ∧ HasSum (fun j ↦ evalAt (G j) t) (evalAt F t) ∧
      seriesNorm F t ≤ ∑' j : ℕ, B j := by
  have hdom : Summable fun j ↦ ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n (G j)) : ℝ) * t ^ n| :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      (fun j ↦ (seriesNorm_def (G j) t).symm ▸ hBd j) hB
  obtain ⟨hF, hHas⟩ := hasSum_evalAt_of_summable_norm hformal hG hdom
  obtain ⟨hs1, hs2, htsum_eq⟩ := tsum_swap_nonneg
    (v := fun j n ↦ |((PowerSeries.coeff (R := ℚ) n (G j)) : ℝ) * t ^ n|)
    (fun _ _ ↦ abs_nonneg _) (fun j ↦ (absSummableAt_def _ _).mp (hG j)) hdom
  have hcs : ∀ n, |((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n| ≤
      ∑' j, |((PowerSeries.coeff (R := ℚ) n (G j)) : ℝ) * t ^ n| := fun n ↦ by
    have hc := ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hformal n).map
      (Rat.castHom ℝ) (by fun_prop) |>.mul_right (t ^ n)
    rw [← show ∑' j, ((PowerSeries.coeff (R := ℚ) n (G j)) : ℝ) * t ^ n =
        ((PowerSeries.coeff (R := ℚ) n F) : ℝ) * t ^ n by simpa using hc.tsum_eq,
      ← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs1 n)
  refine ⟨hF, hHas, ?_⟩
  calc seriesNorm F t
      ≤ ∑' n, ∑' j, |((PowerSeries.coeff (R := ℚ) n (G j)) : ℝ) * t ^ n| := by
        rw [seriesNorm_def]; exact ((absSummableAt_def _ _).mp hF).tsum_le_tsum hcs hs2
    _ = ∑' j, seriesNorm (G j) t := htsum_eq.trans (tsum_congr fun j ↦ (seriesNorm_def _ _).symm)
    _ ≤ ∑' j, B j :=
      (hdom.congr fun j ↦ (seriesNorm_def (G j) t).symm).tsum_le_tsum hBd hB

private lemma two_mul_X_eq : (2 : ℚ⟦X⟧) * PowerSeries.X = PowerSeries.C 2 * PowerSeries.X := by
  rw [map_ofNat]

theorem absSummableAt_one_sub_two_X (t : ℝ) : AbsSummableAt (1 - 2 * PowerSeries.X) t := by
  rw [two_mul_X_eq]; exact (absSummableAt_one t).sub ((absSummableAt_C 2 t).mul (absSummableAt_X t))

theorem evalAt_one_sub_X (t : ℝ) : evalAt (1 - PowerSeries.X) t = 1 - t := by
  rw [evalAt_sub (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X]

theorem evalAt_one_sub_two_X (t : ℝ) : evalAt (1 - 2 * PowerSeries.X) t = 1 - 2 * t := by
  rw [two_mul_X_eq, evalAt_sub (absSummableAt_one t) ((absSummableAt_C 2 t).mul
    (absSummableAt_X t)), evalAt_one, evalAt_mul (absSummableAt_C 2 t) (absSummableAt_X t),
    evalAt_C, evalAt_X]; ring

private lemma isUnit_of_constantCoeff_eq_one {F : ℚ⟦X⟧} (h : PowerSeries.constantCoeff F = 1) :
    IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one)

theorem seriesNorm_two_X_le {s : ℝ} (hs : |s| ≤ 1 / 64) :
    seriesNorm (2 * PowerSeries.X) s ≤ 1 / 32 := by
  rw [two_mul_X_eq]; exact (seriesNorm_mul_le (absSummableAt_C 2 s) (absSummableAt_X s)).trans
    (by rw [seriesNorm_C, seriesNorm_X]; norm_num; linarith)

theorem inv_one_sub_half_bd {W : ℚ⟦X⟧} {s : ℝ} (hcc : PowerSeries.constantCoeff W = 0)
    (hW : AbsSummableAt W s) (hn : seriesNorm W s ≤ 1 / 2) :
    IsUnit (1 - W) ∧ AbsSummableAt (Ring.inverse (1 - W)) s ∧
      seriesNorm (Ring.inverse (1 - W)) s ≤ 2 :=
  let h := absSummableAt_inverse_one_sub hcc hW (by linarith)
  ⟨h.1, h.2.1, h.2.2.trans (by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith)⟩

theorem absNorm_mul {F G : ℚ⟦X⟧} {s a b : ℝ} (ha : 0 ≤ a)
    (hF : AbsSummableAt F s ∧ seriesNorm F s ≤ a) (hG : AbsSummableAt G s ∧ seriesNorm G s ≤ b) :
    AbsSummableAt (F * G) s ∧ seriesNorm (F * G) s ≤ a * b :=
  ⟨hF.1.mul hG.1,
    (seriesNorm_mul_le hF.1 hG.1).trans (mul_le_mul hF.2 hG.2 (seriesNorm_nonneg _ _) ha)⟩

theorem absNorm_prod {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t ∧ seriesNorm (F i) t ≤ b i) :
    AbsSummableAt (∏ i ∈ s, F i) t ∧ seriesNorm (∏ i ∈ s, F i) t ≤ ∏ i ∈ s, b i :=
  ⟨absSummableAt_prod s fun i hi ↦ (hF i hi).1, (seriesNorm_prod_le s fun i hi ↦ (hF i hi).1).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ seriesNorm_nonneg _ _) fun i hi ↦ (hF i hi).2)⟩

theorem absEval_add {F G : ℚ⟦X⟧} {t a b : ℝ}
    (hF : AbsSummableAt F t ∧ evalAt F t = a) (hG : AbsSummableAt G t ∧ evalAt G t = b) :
    AbsSummableAt (F + G) t ∧ evalAt (F + G) t = a + b :=
  ⟨hF.1.add hG.1, by rw [evalAt_add hF.1 hG.1, hF.2, hG.2]⟩

theorem absEval_sub {F G : ℚ⟦X⟧} {t a b : ℝ}
    (hF : AbsSummableAt F t ∧ evalAt F t = a) (hG : AbsSummableAt G t ∧ evalAt G t = b) :
    AbsSummableAt (F - G) t ∧ evalAt (F - G) t = a - b :=
  ⟨hF.1.sub hG.1, by rw [evalAt_sub hF.1 hG.1, hF.2, hG.2]⟩

theorem absEval_mul {F G : ℚ⟦X⟧} {t a b : ℝ}
    (hF : AbsSummableAt F t ∧ evalAt F t = a) (hG : AbsSummableAt G t ∧ evalAt G t = b) :
    AbsSummableAt (F * G) t ∧ evalAt (F * G) t = a * b :=
  ⟨hF.1.mul hG.1, by rw [evalAt_mul hF.1 hG.1, hF.2, hG.2]⟩

theorem absEval_pow {F : ℚ⟦X⟧} {t a : ℝ} (hF : AbsSummableAt F t ∧ evalAt F t = a) (k : ℕ) :
    AbsSummableAt (F ^ k) t ∧ evalAt (F ^ k) t = a ^ k :=
  ⟨hF.1.pow k, by rw [evalAt_pow hF.1 k, hF.2]⟩

theorem absEval_prod {ι : Type*} (s : Finset ι) {F : ι → ℚ⟦X⟧} {t : ℝ} {f : ι → ℝ}
    (hF : ∀ i ∈ s, AbsSummableAt (F i) t ∧ evalAt (F i) t = f i) :
    AbsSummableAt (∏ i ∈ s, F i) t ∧ evalAt (∏ i ∈ s, F i) t = ∏ i ∈ s, f i :=
  ⟨absSummableAt_prod s fun i hi ↦ (hF i hi).1, by
    rw [evalAt_prod s fun i hi ↦ (hF i hi).1]; exact Finset.prod_congr rfl fun i hi ↦ (hF i hi).2⟩

theorem absEval_inv {U : ℚ⟦X⟧} {t a : ℝ} (hu : IsUnit U)
    (hU : AbsSummableAt U t ∧ evalAt U t = a) (hInv : AbsSummableAt (Ring.inverse U) t) :
    AbsSummableAt (Ring.inverse U) t ∧ evalAt (Ring.inverse U) t = a⁻¹ :=
  ⟨hInv, by rw [(evalAt_inverse hu hU.1 hInv).2, hU.2]⟩

private lemma order_X_pow_mul_ge {k m : ℕ} (R : ℚ⟦X⟧) (hk : k ≤ m) :
    ((k : ℕ) : ℕ∞) ≤ (PowerSeries.X ^ m * R).order :=
  (Nat.cast_le.mpr hk |>.trans (by rw [PowerSeries.order_X_pow]; exact le_self_add)).trans
    (PowerSeries.le_order_mul _ _)

private lemma sum_Icc_one (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, i = Nat.choose (m + 1) 2 := by
  induction m with | zero => simp | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, choose_succ_two_add m]; ring

private lemma choose_two_add_two (j : ℕ) :
    Nat.choose (j + 2) 2 = Nat.choose j 2 + 2 * j + 1 := by
  simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]; ring

private lemma cancel_XQ (a b m : ℕ) (hb : 1 ≤ b) (hm : a + b - 1 = m) :
    ((1 : ℚ⟦X⟧) - PowerSeries.X) ^ a * Ring.inverse (1 - PowerSeries.X) *
      PowerSeries.X ^ b * Ring.inverse (((1 : ℚ⟦X⟧) - PowerSeries.X) ^ m) =
    (PowerSeries.X * Ring.inverse (1 - PowerSeries.X)) ^ b := by
  subst hm; set P : ℚ⟦X⟧ := 1 - PowerSeries.X
  have hu : IsUnit P := isUnit_of_constantCoeff_eq_one (by simp [P])
  refine (hu.mul (hu.pow (a + b - 1))).mul_right_cancel ?_
  have h1 : P * Ring.inverse P = 1 := Ring.mul_inverse_cancel _ hu
  have hp : P * P ^ (a + b - 1) = P ^ a * P ^ b := by rw [← pow_succ', ← pow_add]; congr 1; omega
  calc _ = P ^ a * PowerSeries.X ^ b * (P * Ring.inverse P) *
          (P ^ (a + b - 1) * Ring.inverse (P ^ (a + b - 1))) := by ring
    _ = P ^ a * (P * Ring.inverse P) ^ b * PowerSeries.X ^ b := by
        rw [h1, Ring.mul_inverse_cancel _ (hu.pow _), one_pow, mul_one, mul_one, mul_one]
    _ = (PowerSeries.X * Ring.inverse P) ^ b * (P * P ^ (a + b - 1)) := by
        rw [hp, mul_pow, mul_pow]; ring

/-- Formal `ℚ⟦X⟧` generating function for `21-2`-avoiding Catalan words. -/
theorem catalanAvoid21Series_212_eq :
    let factor1 : ℕ → ℚ⟦X⟧ := fun i ↦ (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ i -
      (1 - PowerSeries.X) * PowerSeries.X ^ i
    let factor2 : ℕ → ℚ⟦X⟧ := fun i ↦ (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ (2 * i) -
      PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (i + 1) + PowerSeries.X ^ (2 * i + 1)
    let term1 : ℕ → ℚ⟦X⟧ := fun j ↦
      PowerSeries.X ^ (2 * j + 3) * (1 - PowerSeries.X) ^ (Nat.choose j 2) *
        Ring.inverse (1 - PowerSeries.X) * (∏ i ∈ Finset.Icc 1 (j + 1), factor1 i) *
        Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), factor2 i)
    let term2 : ℕ → ℚ⟦X⟧ := fun j ↦
      PowerSeries.X ^ (2 * j + 3) * (1 - 2 * PowerSeries.X) *
        (1 - PowerSeries.X) ^ (Nat.choose (j + 1) 2) * Ring.inverse (1 - PowerSeries.X) *
        (∏ i ∈ Finset.Icc 1 (j + 1), factor1 i) *
        Ring.inverse (((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ j -
          PowerSeries.X ^ (j + 1)) * ∏ i ∈ Finset.Icc 1 (j + 1), factor2 i)
    Summable term1 ∧ Summable term2 ∧ IsUnit (1 - 2 * PowerSeries.X - ∑' j : ℕ, term2 j) ∧
      catalanAvoid21Series ℚ 2 1 2 =
        (PowerSeries.X + ∑' j : ℕ, term1 j) *
          Ring.inverse (1 - 2 * PowerSeries.X - ∑' j : ℕ, term2 j) := by
  intro factor1 factor2 term1 term2
  let s₀ : ℝ := 1 / 64; have hs₀ : 0 < s₀ := by norm_num [s₀]
  let P : ℚ⟦X⟧ := 1 - PowerSeries.X
  have h1X_abs : AbsSummableAt P s₀ := (absSummableAt_one s₀).sub (absSummableAt_X s₀)
  have h12X_abs := absSummableAt_one_sub_two_X s₀
  have h2X_abs : AbsSummableAt (2 * PowerSeries.X) s₀ := by
    rw [two_mul_X_eq]; exact (absSummableAt_C 2 s₀).mul (absSummableAt_X s₀)
  have hn1X : seriesNorm P s₀ ≤ 65 / 64 :=
    (seriesNorm_sub_le (absSummableAt_one s₀) (absSummableAt_X s₀)).trans (by simp [s₀]; norm_num)
  have hn12X : seriesNorm (1 - 2 * PowerSeries.X) s₀ ≤ 33 / 32 :=
    (seriesNorm_sub_le (absSummableAt_one s₀) h2X_abs).trans
      (by simp; linarith [seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])])
  have h1X_inv := inv_one_sub_half_bd (W := PowerSeries.X) (s := s₀)
    (by simp) (absSummableAt_X s₀) (by simp [s₀]; norm_num)
  have h1X_unit : IsUnit P := h1X_inv.1
  let Q : ℚ⟦X⟧ := PowerSeries.X * Ring.inverse P
  have hQi : ∀ k, P ^ k * Q ^ k = PowerSeries.X ^ k := fun k ↦ by
    rw [← mul_pow]; dsimp only [Q]; rw [mul_left_comm, Ring.mul_inverse_cancel _ h1X_unit, mul_one]
  have hQ_abs : AbsSummableAt Q s₀ := (absSummableAt_X s₀).mul h1X_inv.2.1
  have hQ_norm : seriesNorm Q s₀ ≤ 1 / 32 :=
    (absNorm_mul (a := 1 / 64) (b := 2) (by norm_num) ⟨absSummableAt_X s₀, by simp [s₀]⟩
      ⟨h1X_inv.2.1, h1X_inv.2.2⟩).2.trans (by norm_num)
  have hQ_cc : PowerSeries.constantCoeff Q = 0 := by simp [Q]
  let A : ℕ → ℚ⟦X⟧ := fun i ↦ 1 - (2 * PowerSeries.X + P * Q ^ i)
  let B : ℕ → ℚ⟦X⟧ := fun i ↦ 1 - (2 * PowerSeries.X + P * Q ^ i - PowerSeries.X * Q ^ (2 * i))
  let C : ℕ → ℚ⟦X⟧ := fun j ↦ 1 - (2 * PowerSeries.X + PowerSeries.X * Q ^ j)
  have hf1_eq : ∀ i, factor1 i = P ^ i * A i := fun i ↦ by
    dsimp only [factor1, A]
    rw [mul_sub, mul_one, mul_add, mul_left_comm _ P, hQi i]
    dsimp [P]; ring
  have hf2_eq : ∀ i, factor2 i = P ^ (2 * i) * B i := fun i ↦ by
    have hsp : P ^ (2 * i) * (P * Q ^ i) = PowerSeries.X ^ i * P ^ (i + 1) := by
      rw [two_mul, pow_add, pow_succ P i,
        show P ^ i * P ^ i * (P * Q ^ i) = (P ^ i * Q ^ i) * (P ^ i * P) by ring, hQi i]
    dsimp only [factor2, B]; rw [mul_sub, mul_one, mul_sub, mul_add, hsp,
      show P ^ (2 * i) * (PowerSeries.X * Q ^ (2 * i)) = PowerSeries.X * (P ^ (2 * i) * Q ^ (2 * i))
        by ring, hQi (2 * i), ← pow_succ' PowerSeries.X (2 * i)]; dsimp [P]; ring
  have hC_eq : ∀ j, (1 - 2 * PowerSeries.X) * P ^ j - PowerSeries.X ^ (j + 1) = P ^ j * C j :=
    fun j ↦ by dsimp only [C]; rw [mul_sub, mul_one, mul_add, mul_left_comm _ PowerSeries.X,
      hQi j, ← pow_succ' PowerSeries.X j]; ring
  have hn_1XQ : ∀ i : ℕ, 1 ≤ i → seriesNorm (P * Q ^ i) s₀ ≤ 65 / 64 * (1 / 32) := fun i hi ↦
    (absNorm_mul (a := 65 / 64) (b := 1 / 32) (by norm_num) ⟨h1X_abs, hn1X⟩ ⟨hQ_abs.pow i,
      (seriesNorm_pow_le hQ_abs i).trans ((pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm i).trans
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)))⟩).2
  have hn_XQ : ∀ k : ℕ, seriesNorm (PowerSeries.X * Q ^ k) s₀ ≤ (1 / 64) * (1 / 32) ^ k := fun k ↦
    (absNorm_mul (a := 1 / 64) (b := (1 / 32) ^ k) (by norm_num) ⟨absSummableAt_X s₀, by simp [s₀]⟩
      ⟨hQ_abs.pow k, (seriesNorm_pow_le hQ_abs k).trans
        (pow_le_pow_left₀ (seriesNorm_nonneg _ _) hQ_norm k)⟩).2
  have hA_bd : ∀ i, 1 ≤ i → AbsSummableAt (A i) s₀ ∧ seriesNorm (A i) s₀ ≤ 2 := fun i hi ↦ by
    have := hn_1XQ i hi; have := seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])
    have ha := h2X_abs.add (h1X_abs.mul (hQ_abs.pow i))
    have := seriesNorm_add_le h2X_abs (h1X_abs.mul (hQ_abs.pow i))
    exact ⟨(absSummableAt_one s₀).sub ha, (seriesNorm_sub_le (absSummableAt_one s₀) ha).trans
      (by simp; linarith)⟩
  have hB_bd : ∀ i, 1 ≤ i → IsUnit (B i) ∧ AbsSummableAt (Ring.inverse (B i)) s₀ ∧
      seriesNorm (Ring.inverse (B i)) s₀ ≤ 2 := fun i hi ↦ by
    have hpow2 : (1 / 32 : ℝ) ^ (2 * i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := hn_1XQ i hi; have := seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])
    have : seriesNorm (PowerSeries.X * Q ^ (2 * i)) s₀ ≤ 1 / 64 :=
      (hn_XQ (2 * i)).trans (by nlinarith)
    have ha1 := h2X_abs.add (h1X_abs.mul (hQ_abs.pow i))
    have ha2 := (absSummableAt_X s₀).mul (hQ_abs.pow (2 * i))
    have := seriesNorm_add_le h2X_abs (h1X_abs.mul (hQ_abs.pow i))
    have := seriesNorm_sub_le ha1 ha2
    exact inv_one_sub_half_bd (by simp [hQ_cc]; omega) (ha1.sub ha2) (by linarith)
  have hC_bd : ∀ j, IsUnit (C j) ∧ AbsSummableAt (Ring.inverse (C j)) s₀ ∧
      seriesNorm (Ring.inverse (C j)) s₀ ≤ 2 := fun j ↦ by
    have := seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])
    have : seriesNorm (PowerSeries.X * Q ^ j) s₀ ≤ 1 / 64 := (hn_XQ j).trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    exact inv_one_sub_half_bd (by simp [hQ_cc]) (h2X_abs.add ((absSummableAt_X s₀).mul
      (hQ_abs.pow j))) ((seriesNorm_add_le h2X_abs ((absSummableAt_X s₀).mul
        (hQ_abs.pow j))).trans (by linarith))
  have hf1_prod : ∀ j, ∏ i ∈ Finset.Icc 1 (j + 1), factor1 i =
      P ^ Nat.choose (j + 2) 2 * ∏ i ∈ Finset.Icc 1 (j + 1), A i := fun j ↦ by
    simp_rw [hf1_eq, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum (Finset.Icc 1 (j + 1)) (fun i ↦ i) P, sum_Icc_one]
  have hf2_prod : ∀ j, IsUnit (∏ i ∈ Finset.Icc 1 (j + 1), B i) ∧
      ∏ i ∈ Finset.Icc 1 (j + 1), factor2 i =
        P ^ (2 * Nat.choose (j + 2) 2) * ∏ i ∈ Finset.Icc 1 (j + 1), B i := fun j ↦ by
    refine ⟨(inverse_prod_of_isUnit _ fun i hi ↦ (hB_bd i (Finset.mem_Icc.mp hi).1).1).1, ?_⟩
    simp_rw [hf2_eq, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum (Finset.Icc 1 (j + 1)) (fun i ↦ 2 * i) P, ← Finset.mul_sum,
      sum_Icc_one]
  have hterm1_Q : ∀ j, term1 j = PowerSeries.X * Q ^ (2 * j + 2) *
      (∏ i ∈ Finset.Icc 1 (j + 1), A i) * Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), B i) :=
    fun j ↦ by
      obtain ⟨hBu, hf2p⟩ := hf2_prod j
      have hQ1 := cancel_XQ (Nat.choose j 2 + Nat.choose (j + 2) 2) (2 * j + 2)
        (2 * Nat.choose (j + 2) 2) (by omega) (by have := choose_two_add_two j; omega)
      dsimp only [term1]; rw [show (1 : ℚ⟦X⟧) - PowerSeries.X = P from rfl, hf1_prod j, hf2p,
        inverse_mul_of_isUnit (h1X_unit.pow _) hBu]
      dsimp only [P, Q] at hQ1 ⊢; rw [← hQ1, show 2 * j + 3 = 1 + (2 * j + 2) by omega,
        pow_add PowerSeries.X, pow_one, pow_add ((1 : ℚ⟦X⟧) - PowerSeries.X)]; ring
  have hterm2_Q : ∀ j, term2 j = PowerSeries.X * Q ^ (2 * j + 2) * (1 - 2 * PowerSeries.X) *
      (∏ i ∈ Finset.Icc 1 (j + 1), A i) * Ring.inverse (C j * ∏ i ∈ Finset.Icc 1 (j + 1), B i) :=
    fun j ↦ by
      obtain ⟨hBu, hf2p⟩ := hf2_prod j
      have hQ2 := cancel_XQ (Nat.choose (j + 1) 2 + Nat.choose (j + 2) 2) (2 * j + 2)
        (j + 2 * Nat.choose (j + 2) 2) (by omega) (by have := choose_succ_two_add j; omega)
      dsimp only [term2]; rw [show (1 : ℚ⟦X⟧) - PowerSeries.X = P from rfl, hf1_prod j, hC_eq j,
        hf2p, show (P ^ j * C j) * (P ^ (2 * Nat.choose (j + 2) 2) *
          ∏ i ∈ Finset.Icc 1 (j + 1), B i) = P ^ (j + 2 * Nat.choose (j + 2) 2) *
            (C j * ∏ i ∈ Finset.Icc 1 (j + 1), B i) by rw [pow_add]; ring,
        inverse_mul_of_isUnit (h1X_unit.pow _) ((hC_bd j).1.mul hBu)]
      dsimp only [P, Q] at hQ2 ⊢; rw [← hQ2, show 2 * j + 3 = 1 + (2 * j + 2) by omega,
        pow_add PowerSeries.X, pow_one, pow_add ((1 : ℚ⟦X⟧) - PowerSeries.X)]; ring
  have hsum_t1 : Summable term1 := summable_of_order_ge_linear (c := 2) (by omega) fun j ↦ by
    rw [show term1 j = PowerSeries.X ^ (2 * j + 3) * (P ^ Nat.choose j 2 * Ring.inverse P *
      (∏ i ∈ Finset.Icc 1 (j + 1), factor1 i) *
      Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), factor2 i)) by dsimp [term1, P]; ring]
    exact order_X_pow_mul_ge _ (by omega)
  have ht2_fac : ∀ j, ∃ R, term2 j = PowerSeries.X ^ (2 * j + 3) * R := fun j ↦
    ⟨(1 - 2 * PowerSeries.X) * P ^ Nat.choose (j + 1) 2 * Ring.inverse P *
      (∏ i ∈ Finset.Icc 1 (j + 1), factor1 i) * Ring.inverse (((1 - 2 * PowerSeries.X) * P ^ j -
        PowerSeries.X ^ (j + 1)) * ∏ i ∈ Finset.Icc 1 (j + 1), factor2 i),
      by dsimp [term2, P]; ring⟩
  have hsum_t2 : Summable term2 := summable_of_order_ge_linear (c := 2) (by omega) fun j ↦ by
    obtain ⟨R, hR⟩ := ht2_fac j; rw [hR]; exact order_X_pow_mul_ge _ (by omega)
  have hcc_t2 : ∀ j, PowerSeries.constantCoeff (term2 j) = 0 := fun j ↦ by
    obtain ⟨R, hR⟩ := ht2_fac j
    rw [hR, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  have hden_unit : IsUnit (1 - 2 * PowerSeries.X - ∑' j : ℕ, term2 j) :=
    isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_tsum_of_order hsum_t2 hcc_t2])
  have hAB : ∀ j : ℕ,
      (AbsSummableAt (∏ i ∈ Finset.Icc 1 (j + 1), A i) s₀ ∧
        seriesNorm (∏ i ∈ Finset.Icc 1 (j + 1), A i) s₀ ≤ 2 ^ (j + 1)) ∧
      (AbsSummableAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), B i)) s₀ ∧
        seriesNorm (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), B i)) s₀ ≤ 2 ^ (j + 1)) := fun j ↦ by
    obtain ⟨_, hBinv⟩ := inverse_prod_of_isUnit (Finset.Icc 1 (j + 1))
      fun i hi ↦ (hB_bd i (Finset.mem_Icc.mp hi).1).1
    have hAa := absNorm_prod (Finset.Icc 1 (j + 1)) (b := fun _ ↦ (2 : ℝ))
      fun i hi ↦ hA_bd i (Finset.mem_Icc.mp hi).1
    have hBa := absNorm_prod (Finset.Icc 1 (j + 1)) (b := fun _ ↦ (2 : ℝ))
      fun i hi ↦ (hB_bd i (Finset.mem_Icc.mp hi).1).2
    rw [Finset.prod_const, Nat.card_Icc, show j + 1 + 1 - 1 = j + 1 by omega] at hAa hBa
    exact ⟨hAa, by rw [hBinv]; exact hBa⟩
  have hterm1_abs : ∀ j, AbsSummableAt (term1 j) s₀ ∧
      seriesNorm (term1 j) s₀ ≤ (1 / 64) * (1 / 256 : ℝ) ^ (j + 1) := fun j ↦ by
    rw [hterm1_Q j]
    have h := absNorm_mul (a := 1 / 64 * (1 / 32) ^ (2 * j + 2) * 2 ^ (j + 1)) (b := 2 ^ (j + 1))
      (by positivity) (absNorm_mul (a := 1 / 64 * (1 / 32) ^ (2 * j + 2)) (b := 2 ^ (j + 1))
        (by positivity) ⟨(absSummableAt_X s₀).mul (hQ_abs.pow _), hn_XQ (2 * j + 2)⟩ (hAB j).1)
      (hAB j).2
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul,
      show (1 / 32 : ℝ) ^ 2 = 1 / 1024 by norm_num,
      show (1 / 64 : ℝ) * (1 / 1024) ^ (j + 1) * 2 ^ (j + 1) * 2 ^ (j + 1) =
        (1 / 64) * ((1 / 1024 : ℝ) * 2 * 2) ^ (j + 1) by rw [mul_pow, mul_pow]; ring]; norm_num
  have hterm2_abs : ∀ j, AbsSummableAt (term2 j) s₀ ∧
      seriesNorm (term2 j) s₀ ≤ 3 * (1 / 64) * (1 / 256 : ℝ) ^ (j + 1) := fun j ↦ by
    obtain ⟨hBu, _⟩ := hf2_prod j
    have hCB := absNorm_mul (a := 2) (b := 2 ^ (j + 1)) (by norm_num)
      ⟨(hC_bd j).2.1, (hC_bd j).2.2⟩ (hAB j).2
    rw [← inverse_mul_of_isUnit (hC_bd j).1 hBu] at hCB; rw [hterm2_Q j]
    have h := absNorm_mul (a := 1 / 64 * (1 / 32) ^ (2 * j + 2) * (33 / 32) * 2 ^ (j + 1))
      (b := 2 * 2 ^ (j + 1)) (by positivity) (absNorm_mul
        (a := 1 / 64 * (1 / 32) ^ (2 * j + 2) * (33 / 32)) (b := 2 ^ (j + 1)) (by positivity)
        (absNorm_mul (a := 1 / 64 * (1 / 32) ^ (2 * j + 2)) (b := 33 / 32) (by positivity)
          ⟨(absSummableAt_X s₀).mul (hQ_abs.pow _), hn_XQ (2 * j + 2)⟩ ⟨h12X_abs, hn12X⟩)
        (hAB j).1) hCB
    refine ⟨h.1, h.2.trans ?_⟩
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul,
      show (1 / 32 : ℝ) ^ 2 = 1 / 1024 by norm_num,
      show (1 / 64 : ℝ) * (1 / 1024) ^ (j + 1) * (33 / 32) * 2 ^ (j + 1) * (2 * 2 ^ (j + 1)) =
        (66 / 32) * (1 / 64) * ((1 / 1024 : ℝ) * 2 * 2) ^ (j + 1) by rw [mul_pow, mul_pow]; ring,
      show (1 / 1024 : ℝ) * 2 * 2 = 1 / 256 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hgeom_256 : Summable fun j : ℕ ↦ (1 / 256 : ℝ) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨hT1_abs, _, _⟩ := seriesNorm_tsum_le hsum_t1.hasSum (fun j ↦ (hterm1_abs j).1)
    (fun j ↦ (hterm1_abs j).2) (hgeom_256.mul_left (1 / 64))
  obtain ⟨hT2_abs, _, hT2_norm_le⟩ := seriesNorm_tsum_le hsum_t2.hasSum (fun j ↦ (hterm2_abs j).1)
    (fun j ↦ (hterm2_abs j).2) (hgeom_256.mul_left (3 * (1 / 64)))
  have hT2_norm : seriesNorm (∑' j : ℕ, term2 j) s₀ ≤ 1 / 4 := hT2_norm_le.trans (by
    have hg : (∑' j : ℕ, (1 / 256 : ℝ) ^ (j + 1)) = (1 / 256) * ∑' j : ℕ, (1 / 256 : ℝ) ^ j := by
      simp_rw [pow_succ', tsum_mul_left]
    rw [tsum_mul_left, hg, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hden_eq_sub : 1 - 2 * PowerSeries.X - ∑' j : ℕ, term2 j =
      1 - (2 * PowerSeries.X + ∑' j : ℕ, term2 j) := by ring
  have hden_inv := absSummableAt_inverse_one_sub
    (by simp [constantCoeff_tsum_of_order hsum_t2 hcc_t2]) (h2X_abs.add hT2_abs)
    ((seriesNorm_add_le h2X_abs hT2_abs).trans_lt
      (by linarith [seriesNorm_two_X_le (s := s₀) (by norm_num [s₀])]))
  have hrhs_abs : AbsSummableAt ((PowerSeries.X + ∑' j : ℕ, term1 j) *
      Ring.inverse (1 - 2 * PowerSeries.X - ∑' j : ℕ, term2 j)) s₀ := by
    rw [hden_eq_sub]; exact ((absSummableAt_X s₀).add hT1_abs).mul hden_inv.2.1
  refine ⟨hsum_t1, hsum_t2, hden_unit, eq_of_evalAt_eq_on_Ioo hs₀
    (absSummableAt_catalanAvoid21Series 2 1 2 (by norm_num [s₀])) hrhs_abs fun t ht ↦ ?_⟩
  have ht_le : |t| ≤ |s₀| := by rw [abs_of_pos ht.1, abs_of_pos hs₀]; exact ht.2.le
  have ht_lt : t ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨ht.1, ht.2.trans (by norm_num [s₀])⟩
  obtain ⟨hT1_t, hHas1_t, _⟩ := seriesNorm_tsum_le hsum_t1.hasSum
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hterm1_abs j).1).1)
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hterm1_abs j).1).2.trans (hterm1_abs j).2)
    (hgeom_256.mul_left (1 / 64))
  obtain ⟨hT2_t, hHas2_t, _⟩ := seriesNorm_tsum_le hsum_t2.hasSum
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hterm2_abs j).1).1)
    (fun j ↦ (absSummableAt_of_abs_le ht_le (hterm2_abs j).1).2.trans (hterm2_abs j).2)
    (hgeom_256.mul_left (3 * (1 / 64)))
  have hden_t := (absSummableAt_of_abs_le ht_le (hden_eq_sub ▸ hden_inv.2.1)).1
  have h1X_e : AbsSummableAt P t ∧ evalAt P t = 1 - t :=
    ⟨(absSummableAt_one t).sub (absSummableAt_X t), evalAt_one_sub_X t⟩
  have h12X_e : AbsSummableAt (1 - 2 * PowerSeries.X) t ∧
      evalAt (1 - 2 * PowerSeries.X) t = 1 - 2 * t :=
    ⟨absSummableAt_one_sub_two_X t, evalAt_one_sub_two_X t⟩
  have h1X_inv_e := absEval_inv h1X_unit h1X_e (absSummableAt_of_abs_le ht_le h1X_inv.2.1).1
  have ht1 : 1 - t ≠ 0 := by linarith [ht.1, ht_lt.2]
  have hf1_e : ∀ i, AbsSummableAt (factor1 i) t ∧
      evalAt (factor1 i) t = (1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i := fun i ↦
    absEval_sub (absEval_mul h12X_e (absEval_pow h1X_e i))
      (absEval_mul h1X_e ⟨absSummableAt_X_pow i t, evalAt_X_pow i t⟩)
  have hf2_e : ∀ i, AbsSummableAt (factor2 i) t ∧ evalAt (factor2 i) t =
      (1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1) := fun i ↦
    absEval_add (absEval_sub (absEval_mul h12X_e (absEval_pow h1X_e (2 * i)))
      (absEval_mul ⟨absSummableAt_X_pow i t, evalAt_X_pow i t⟩ (absEval_pow h1X_e (i + 1))))
      ⟨absSummableAt_X_pow (2 * i + 1) t, evalAt_X_pow (2 * i + 1) t⟩
  have hf2_prod_unit : ∀ j, IsUnit (∏ i ∈ Finset.Icc 1 (j + 1), factor2 i) := fun j ↦
    (inverse_prod_of_isUnit _ fun i hi ↦ isUnit_of_constantCoeff_eq_one
      (by obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
          simp [factor2])).1
  have hf2_inv_e : ∀ j, AbsSummableAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), factor2 i)) t ∧
      evalAt (Ring.inverse (∏ i ∈ Finset.Icc 1 (j + 1), factor2 i)) t = (∏ i ∈ Finset.Icc 1 (j + 1),
        ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1)))⁻¹ :=
    fun j ↦ absEval_inv (hf2_prod_unit j) (absEval_prod _ fun i _ ↦ hf2_e i) (by
      obtain ⟨hBu, hBinv⟩ := inverse_prod_of_isUnit (Finset.Icc 1 (j + 1))
        fun i hi ↦ (hB_bd i (Finset.mem_Icc.mp hi).1).1
      rw [(hf2_prod j).2, inverse_mul_of_isUnit (h1X_unit.pow _) hBu, hBinv,
        inverse_pow_of_isUnit h1X_unit]
      exact (absSummableAt_of_abs_le ht_le ((h1X_inv.2.1.pow _).mul
        (absSummableAt_prod _ fun i hi ↦ (hB_bd i (Finset.mem_Icc.mp hi).1).2.1))).1)
  have hzpow : ∀ m : ℕ, (1 - t) ^ m * (1 - t)⁻¹ = (1 - t) ^ ((m : ℤ) - 1) := fun m ↦ by
    rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ ht1]; rfl
  have ht1_eval : ∀ j, evalAt (term1 j) t =
      (t ^ (2 * j + 3) * (1 - t) ^ ((Nat.choose j 2 : ℤ) - 1) *
        ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) /
        ∏ i ∈ Finset.Icc 1 (j + 1),
          ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1)) :=
    fun j ↦ by
      have h := (absEval_mul (absEval_mul (absEval_mul (absEval_mul
        ⟨absSummableAt_X_pow (2 * j + 3) t, evalAt_X_pow (2 * j + 3) t⟩
        (absEval_pow h1X_e (Nat.choose j 2))) h1X_inv_e)
        (absEval_prod (Finset.Icc 1 (j + 1)) fun i _ ↦ hf1_e i)) (hf2_inv_e j)).2
      dsimp only [term1]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl, h, ← div_eq_mul_inv,
        mul_assoc (t ^ (2 * j + 3)), hzpow]
  have ht2_eval : ∀ j, evalAt (term2 j) t =
      (t ^ (2 * j + 3) * (1 - 2 * t) * (1 - t) ^ ((Nat.choose (j + 1) 2 : ℤ) - 1) *
        ∏ i ∈ Finset.Icc 1 (j + 1), ((1 - 2 * t) * (1 - t) ^ i - (1 - t) * t ^ i)) /
        (((1 - 2 * t) * (1 - t) ^ j - t ^ (j + 1)) * ∏ i ∈ Finset.Icc 1 (j + 1),
          ((1 - 2 * t) * (1 - t) ^ (2 * i) - t ^ i * (1 - t) ^ (i + 1) + t ^ (2 * i + 1))) :=
    fun j ↦ by
      let G : ℚ⟦X⟧ := (1 - 2 * PowerSeries.X) * P ^ j - PowerSeries.X ^ (j + 1)
      have hGu : IsUnit G := isUnit_of_constantCoeff_eq_one (by simp [G, P])
      have hG_inv_t : AbsSummableAt (Ring.inverse G) t := by
        rw [show G = P ^ j * C j from hC_eq j, inverse_mul_of_isUnit (h1X_unit.pow _) (hC_bd j).1,
          inverse_pow_of_isUnit h1X_unit]
        exact (absSummableAt_of_abs_le ht_le ((h1X_inv.2.1.pow j).mul (hC_bd j).2.1)).1
      have hinv_e := absEval_inv (hGu.mul (hf2_prod_unit j))
        (absEval_mul (absEval_sub (absEval_mul h12X_e (absEval_pow h1X_e j))
          ⟨absSummableAt_X_pow (j + 1) t, evalAt_X_pow (j + 1) t⟩)
          (absEval_prod (Finset.Icc 1 (j + 1)) fun i _ ↦ hf2_e i))
        (by rw [inverse_mul_of_isUnit hGu (hf2_prod_unit j)]; exact hG_inv_t.mul (hf2_inv_e j).1)
      have h := (absEval_mul (absEval_mul (absEval_mul (absEval_mul (absEval_mul
        ⟨absSummableAt_X_pow (2 * j + 3) t, evalAt_X_pow (2 * j + 3) t⟩ h12X_e)
        (absEval_pow h1X_e (Nat.choose (j + 1) 2))) h1X_inv_e)
        (absEval_prod (Finset.Icc 1 (j + 1)) fun i _ ↦ hf1_e i)) hinv_e).2
      dsimp only [term2]; rw [show (1 - PowerSeries.X : ℚ⟦X⟧) = P from rfl, h, ← div_eq_mul_inv,
        mul_assoc (t ^ (2 * j + 3) * (1 - 2 * t)), hzpow]
  have hgf_eq := (c21_212_real_gf_eq ht_lt).2.2.2
  rw [(hasSum_catalanAvoid21Series_real 2 1 2
    (by rw [abs_of_pos ht.1]; linarith [ht_lt.2])).tsum_eq] at hgf_eq
  rw [evalAt_mul ((absSummableAt_X t).add hT1_t) hden_t, evalAt_add (absSummableAt_X t) hT1_t,
    evalAt_X, ← hHas1_t.tsum_eq, (evalAt_inverse hden_unit (h12X_e.1.sub hT2_t) hden_t).2,
    evalAt_sub h12X_e.1 hT2_t, h12X_e.2, ← hHas2_t.tsum_eq, ← div_eq_mul_inv, hgf_eq]
  simp_rw [ht1_eval, ht2_eval]

end Papers.arxiv_2405_12435

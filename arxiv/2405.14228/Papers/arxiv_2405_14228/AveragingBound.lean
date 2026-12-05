module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14228.BoundaryPuncturing
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Averaging Bound, Singleton Bounds, $t$-Balanced Codes, and Cube Anticodes (`arXiv:2405.14228v1`)

This module formalizes the Singleton-type bounds from Section 2 (`lines 142–150`) and the averaging
bound, $t$-balanced codes, MDS codes, cube anticodes, and the $2$-balanced alternating group code
from the second half of Section 3 (`lines 265–325`) of Benjamin Jany and Alberto Ravagnani,
*$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`).

## Main declarations

* `Papers.arxiv_2405_14228.card_le_factorial_div_of_choose_lt`,
  `Papers.arxiv_2405_14228.codeMinKendallDist_le_choose_two_of_gt_factorial_div`,
  `Papers.arxiv_2405_14228.codeMinKendallDist_le_choose_two_add_one_of_eq_factorial_div`:
  the averaging bound (`|C| ≤ n! / t!` when `d_K(C) > t.choose 2`) and the two Singleton-type
  minimum-distance bounds (`d_K(C) ≤ t.choose 2` when `|C| > n! / t!`, and
  `d_K(C) ≤ t.choose 2 + 1` when `|C| = n! / t!`).
* `Papers.arxiv_2405_14228.IsTBalancedCode`,
  `Papers.arxiv_2405_14228.IsKendallMDSCode`,
  `Papers.arxiv_2405_14228.codeMinKendallDist_eq_choose_add_one`,
  `Papers.arxiv_2405_14228.IsTBalancedCode.isKendallMDSCode`,
  `Papers.arxiv_2405_14228.isKendallMDSCode_iff_isTBalancedCode_of_card_eq_factorial_div`:
  $t$-balanced codes, Kendall-$\tau$ MDS codes attaining the Singleton-type bound, exact minimum
  distance $\binom{t}{2} + 1$ of $t$-balanced codes, and equivalence with MDS codes of cardinality
  $n! / t!$.
* `Papers.arxiv_2405_14228.cubeAnticode`,
  `Papers.arxiv_2405_14228.card_cubeAnticode`,
  `Papers.arxiv_2405_14228.isGreatest_kendallTauDist_cubeAnticode`,
  `Papers.arxiv_2405_14228.card_mul_card_cubeAnticode_le_factorial`:
  cube anticodes of length `t`, exact cardinality `t!` and diameter $\binom{t}{2}$, and the
  code-anticode derivation of the averaging bound.
* `Papers.arxiv_2405_14228.alternatingGroupCode`,
  `Papers.arxiv_2405_14228.card_alternatingGroupCode`,
  `Papers.arxiv_2405_14228.isTBalancedCode_two_alternatingGroupCode`:
  the even subgroup $A_n$ as a $2$-balanced code for $n \ge 3$.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 2 `lines 142–150` &
  Section 3 `lines 265–325`):
  - Singleton-type bounds (`\label{eq:singl1}`, `lines 142–150`):
    `codeMinKendallDist_le_choose_two_of_gt_factorial_div`,
    `codeMinKendallDist_le_choose_two_add_one_of_eq_factorial_div`
  - Theorem (`\label{thm:Singletonbound2}`, `lines 266–283`):
    `card_le_factorial_div_of_forall_dist_gt`, `card_le_factorial_div_of_choose_lt`
  - Definition (`\label{def:TMDS}`, `lines 294–296`): `IsTBalancedCode`
  - MDS code discussion & Corollary (`\label{cor:optmindist}`, `lines 302–311`):
    `IsKendallMDSCode`, `codeMinKendallDist_eq_choose_add_one`,
    `IsTBalancedCode.isKendallMDSCode`,
    `isKendallMDSCode_iff_isTBalancedCode_of_card_eq_factorial_div`
  - Remark (`lines 313–319`): `cubeAnticode`, `card_cubeAnticode`,
    `kendallTauDist_le_of_mem_cubeAnticode`, `isGreatest_kendallTauDist_cubeAnticode`,
    `card_mul_card_cubeAnticode_le_factorial`
  - Even subgroup example (`lines 322–324`): `alternatingGroupCode`,
    `isTBalancedCode_two_alternatingGroupCode`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm PaperLib.Equiv.Perm

section AveragingAndSingletonBounds

/-- Pairwise version of the averaging bound: if `t ≤ n` and every pair of distinct elements of
`C : Finset (Perm (Fin n))` has Kendall-$\tau$ distance strictly greater than `t.choose 2`, then
`C.card ≤ n! / t!`. -/
theorem card_le_factorial_div_of_forall_dist_gt {n t : ℕ} (htn : t ≤ n)
    {C : Finset (Perm (Fin n))}
    (hdist : ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → t.choose 2 < kendallTauDist σ τ) :
    C.card ≤ n.factorial / t.factorial := by
  classical
  have hsub : ∀ k : ℕ, ∀ m : ℕ, t ≤ m → m - t = k →
      ∀ D : Finset (Perm (Fin m)),
        (∀ σ ∈ D, ∀ τ ∈ D, σ ≠ τ → t.choose 2 < kendallTauDist σ τ) →
        D.card ≤ m.factorial / t.factorial := by
    intro k
    induction k with
    | zero =>
      intro m _ hmk D hD
      obtain rfl : m = t := by omega
      rw [Nat.div_self (Nat.factorial_pos m)]
      by_contra hgt
      obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
      have hlt := hD σ hσ τ hτ hne
      have hle := kendallTauDist_le_choose_two σ τ
      omega
    | succ k ih =>
      intro m _ hmk D hD
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have htr : t ≤ r := by omega
      have hslice : ∀ j : Fin (r + 1), (codeSlice D 0 j).card ≤ r.factorial / t.factorial := by
        intro j
        let D' := (codeSlice D 0 j).image (punctureErase 0)
        have hD'card : D'.card = (codeSlice D 0 j).card :=
          card_image_punctureErase_codeSlice_zero D j
        rw [← hD'card]
        refine ih r htr (by omega) D' fun σ' hσ' τ' hτ' hne' ↦ ?_
        rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
        rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
        have h0 : σ 0 = τ 0 := (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
        rw [kendallTauDist_punctureErase_zero h0]
        exact hD σ (mem_codeSlice_iff.mp hσ).1 τ (mem_codeSlice_iff.mp hτ).1
          (fun h ↦ hne' (congrArg _ h))
      calc D.card
          = ∑ j : Fin (r + 1), (codeSlice D 0 j).card := (sum_card_codeSlice D 0).symm
        _ ≤ ∑ _j : Fin (r + 1), (r.factorial / t.factorial) :=
            Finset.sum_le_sum fun j _ ↦ hslice j
        _ = (r + 1) * (r.factorial / t.factorial) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (r + 1).factorial / t.factorial := by
            rw [Nat.factorial_succ, ← Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial htr)]
  exact hsub (n - t) n htn rfl C hdist

/-- Averaging bound: if `C ⊆ Perm (Fin n)` satisfies `t.choose 2 < codeMinKendallDist C` for some
`t ≤ n`, then `C.card ≤ n! / t!`. -/
theorem card_le_factorial_div_of_choose_lt {n t : ℕ} (htn : t ≤ n)
    {C : Finset (Perm (Fin n))} (hdist : t.choose 2 < codeMinKendallDist C) :
    C.card ≤ n.factorial / t.factorial :=
  card_le_factorial_div_of_forall_dist_gt htn fun _ hσ _ hτ hne ↦
    lt_of_lt_of_le hdist (codeMinKendallDist_le_of_ne hσ hτ hne)

/-- First Singleton-type bound: if `t ≤ n` and `C.card > n! / t!`, then
`codeMinKendallDist C ≤ t.choose 2`. -/
theorem codeMinKendallDist_le_choose_two_of_gt_factorial_div {n t : ℕ}
    (htn : t ≤ n) {C : Finset (Perm (Fin n))}
    (hcard : n.factorial / t.factorial < C.card) :
    codeMinKendallDist C ≤ t.choose 2 := by
  by_contra hgt
  rw [not_le] at hgt
  have hle := card_le_factorial_div_of_choose_lt htn hgt
  omega

private lemma exists_punctured_subcode_card_ge {n k : ℕ} (hk : k ≤ n)
    {C : Finset (Perm (Fin n))} (hd : ℕ)
    (hdist : ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → hd ≤ kendallTauDist σ τ) :
    ∃ D : Finset (Perm (Fin k)),
      n.factorial * D.card ≥ k.factorial * C.card ∧
        ∀ σ ∈ D, ∀ τ ∈ D, σ ≠ τ → hd ≤ kendallTauDist σ τ := by
  classical
  have hsub : ∀ r : ℕ, ∀ m : ℕ, k ≤ m → m - k = r →
      ∀ E : Finset (Perm (Fin m)),
        (∀ σ ∈ E, ∀ τ ∈ E, σ ≠ τ → hd ≤ kendallTauDist σ τ) →
        ∃ D : Finset (Perm (Fin k)),
          m.factorial * D.card ≥ k.factorial * E.card ∧
            ∀ σ ∈ D, ∀ τ ∈ D, σ ≠ τ → hd ≤ kendallTauDist σ τ := by
    intro r
    induction r with
    | zero =>
      intro m _ hmk E hE
      obtain rfl : m = k := by omega
      exact ⟨E, le_rfl, hE⟩
    | succ r ih =>
      intro m _ hmk E hE
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      have hkp : k ≤ p := by omega
      have hex : ∃ j : Fin (p + 1), E.card ≤ (p + 1) * (codeSlice E 0 j).card := by
        by_contra hall
        push Not at hall
        have hsum : (∑ j : Fin (p + 1), (p + 1) * (codeSlice E 0 j).card) <
            ∑ _j : Fin (p + 1), E.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j
        rw [← Finset.mul_sum, sum_card_codeSlice, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
        exact lt_irrefl _ hsum
      obtain ⟨j, hj⟩ := hex
      let E₁ : Finset (Perm (Fin p)) := (codeSlice E 0 j).image (punctureErase 0)
      have hE₁card : E₁.card = (codeSlice E 0 j).card :=
        card_image_punctureErase_codeSlice_zero E j
      have hE₁dist : ∀ σ' ∈ E₁, ∀ τ' ∈ E₁, σ' ≠ τ' → hd ≤ kendallTauDist σ' τ' := by
        intro σ' hσ' τ' hτ' hne'
        rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
        rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
        have h0 : σ 0 = τ 0 := (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
        rw [kendallTauDist_punctureErase_zero h0]
        exact hE σ (mem_codeSlice_iff.mp hσ).1 τ (mem_codeSlice_iff.mp hτ).1
          (fun h ↦ hne' (congrArg _ h))
      obtain ⟨D, hDcard, hDdist⟩ := ih p hkp (by omega) E₁ hE₁dist
      refine ⟨D, ?_, hDdist⟩
      rw [Nat.factorial_succ]
      rw [hE₁card] at hDcard
      nlinarith only [hDcard, hj, Nat.factorial_pos k]
  exact hsub (n - k) n hk rfl C hdist

/-- Second Singleton-type bound: if `1 ≤ t ≤ n - 1` (in particular for `1 ≤ t ≤ n - 2`) and
`C.card = n! / t!`, then `codeMinKendallDist C ≤ t.choose 2 + 1`. -/
theorem codeMinKendallDist_le_choose_two_add_one_of_eq_factorial_div {n t : ℕ}
    (ht₁ : 1 ≤ t) (htn : t ≤ n - 1) {C : Finset (Perm (Fin n))}
    (hcard : C.card = n.factorial / t.factorial) :
    codeMinKendallDist C ≤ t.choose 2 + 1 := by
  classical
  by_contra hgt
  rw [not_le] at hgt
  set d := t.choose 2 + 2
  have hd : d ≤ codeMinKendallDist C := hgt
  obtain ⟨D, hDcard, hDdist⟩ := exists_punctured_subcode_card_ge (k := t + 1) (by omega) d
    (fun σ hσ τ hτ hne ↦ le_trans hd (codeMinKendallDist_le_of_ne hσ hτ hne))
  have hD_ge : t + 1 ≤ D.card := by
    have hfac_eq : n.factorial = (n.factorial / t.factorial) * t.factorial :=
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))).symm
    rw [hcard, Nat.factorial_succ] at hDcard
    have hmul : (n.factorial / t.factorial * t.factorial) * (t + 1) ≤
        (n.factorial / t.factorial * t.factorial) * D.card := by
      calc (n.factorial / t.factorial * t.factorial) * (t + 1)
          = (t + 1) * t.factorial * (n.factorial / t.factorial) := by ring
        _ ≤ n.factorial * D.card := hDcard
        _ = (n.factorial / t.factorial * t.factorial) * D.card := by rw [← hfac_eq]
    have hpos : 0 < n.factorial / t.factorial * t.factorial :=
      Nat.mul_pos (Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos t))
        (Nat.factorial_pos t)
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hcode : IsKendallCode d (D.image Inv.inv) :=
    (isKendallCode_image_inv_iff d D).mpr hDdist
  have hD_le_max : D.card ≤ maxKendallCodeSize (t + 1) d := by
    rw [← Finset.card_image_of_injective D inv_injective]
    exact hcode.card_le_maxKendallCodeSize
  have hc1 : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
  have hc2 : 2 * (t + 1).choose 2 = (t + 1) * t := by
    have hev := (Nat.even_mul_pred_self (t + 1)).two_dvd
    rw [Nat.add_sub_cancel] at hev
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' hev]
  have h2d_gt : (t + 1).choose 2 < 2 * d := by
    have hd_val : d = t.choose 2 + 2 := rfl
    zify [ht₁] at hc1 hc2 hd_val ⊢
    nlinarith only [hc1, hc2, hd_val, (by exact_mod_cast ht₁ : (1 : ℤ) ≤ t)]
  have hplot := maxKendallCodeSize_le_plotkin h2d_gt
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) - ((t + 1).choose 2 : ℝ) := by
    have : ((t + 1).choose 2 : ℝ) < 2 * (d : ℝ) := by exact_mod_cast h2d_gt
    linarith
  have hD_real : (D.card : ℝ) ≤ (2 * (d : ℝ)) / (2 * (d : ℝ) - ((t + 1).choose 2 : ℝ)) :=
    le_trans (by exact_mod_cast hD_le_max) hplot
  rw [le_div_iff₀ hden_pos] at hD_real
  have ht1_real : ((t + 1 : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_ge
  have hc1r : 2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    have h' : 2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rwa [Nat.cast_sub ht₁, Nat.cast_one] at h'
  have hc2r : 2 * ((t + 1).choose 2 : ℝ) = ((t : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hc2
  have hd_real : (d : ℝ) = (t.choose 2 : ℝ) + 2 := by
    dsimp [d]; push_cast; ring
  have hle_mul : ((t : ℝ) + 1) * (2 * (d : ℝ) - ((t + 1).choose 2 : ℝ)) ≤ 2 * (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by simpa using ht1_real) hden_pos.le) hD_real
  have hdiff : 2 * (2 * (d : ℝ) - ((t + 1).choose 2 : ℝ)) = (t : ℝ) ^ 2 - 3 * (t : ℝ) + 8 := by
    linarith
  have hrhs : 2 * (2 * (d : ℝ)) = 2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 8 := by linarith
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht₁
  nlinarith only [hle_mul, hdiff, hrhs, ht_pos, sq_nonneg ((t : ℝ) - 2)]

end AveragingAndSingletonBounds

section TBalancedAndMDS

/-- For `1 ≤ t ≤ n`, a code `C ⊆ Perm (Fin n)` (`2 ≤ C.card`) is *$t$-balanced* if
`t.choose 2 < codeMinKendallDist C` and `C.card = n! / t!`. -/
def IsTBalancedCode {n : ℕ} (t : ℕ) (C : Finset (Perm (Fin n))) : Prop :=
  2 ≤ C.card ∧ 1 ≤ t ∧ t ≤ n ∧ t.choose 2 < codeMinKendallDist C ∧
    C.card = n.factorial / t.factorial

/-- Unfolding equation for `IsTBalancedCode`. -/
theorem isTBalancedCode_def {n : ℕ} (t : ℕ) (C : Finset (Perm (Fin n))) :
    IsTBalancedCode t C =
      (2 ≤ C.card ∧ 1 ≤ t ∧ t ≤ n ∧ t.choose 2 < codeMinKendallDist C ∧
        C.card = n.factorial / t.factorial) := by rfl

/-- Membership-level characterization of `IsTBalancedCode t C`. -/
@[simp, grind =]
theorem isTBalancedCode_iff {n : ℕ} {t : ℕ} {C : Finset (Perm (Fin n))} :
    IsTBalancedCode t C ↔
      2 ≤ C.card ∧ 1 ≤ t ∧ t ≤ n ∧ t.choose 2 < codeMinKendallDist C ∧
        C.card = n.factorial / t.factorial := by rfl

/-- Any $t$-balanced code in `Perm (Fin n)` satisfies `t < n` (`t ≤ n - 1`). -/
theorem IsTBalancedCode.lt_length {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) : t < n := by
  rcases isTBalancedCode_iff.mp hC with ⟨h2, -, htn, -, hcard⟩
  by_contra hge
  have hteq : t = n := by omega
  rw [hteq, Nat.div_self (Nat.factorial_pos n)] at hcard
  omega

/-- Left-translating a code by `α` (`σ ↦ α * σ`, corresponding to right multiplication in the
source paper's convention) preserves `IsTBalancedCode t`. -/
theorem IsTBalancedCode.map_mulLeft {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) (α : Perm (Fin n)) :
    IsTBalancedCode t (C.map (Equiv.mulLeft α).toEmbedding) := by
  rcases isTBalancedCode_iff.mp hC with ⟨h2, ht₁, htn, hdist, hcard⟩
  refine isTBalancedCode_iff.mpr ⟨?_, ht₁, htn, ?_, ?_⟩
  · simpa [Finset.card_map] using h2
  · simpa [codeMinKendallDist_map_mulLeft] using hdist
  · simpa [Finset.card_map] using hcard

/-- A code `C ⊆ Perm (Fin n)` (`2 ≤ C.card`) is a *Kendall-$\tau$ MDS code* (in the sense of
Jiang–Schwartz–Bruck) if its minimum distance attains the Singleton-type bound with equality:
either `C.card = n! / t!` and `codeMinKendallDist C = t.choose 2 + 1` for some `1 ≤ t ≤ n - 1`, or
`n! / t! < C.card < n! / (t - 1)!` and `codeMinKendallDist C = t.choose 2` for some `2 ≤ t ≤ n`. -/
def IsKendallMDSCode {n : ℕ} (C : Finset (Perm (Fin n))) : Prop :=
  2 ≤ C.card ∧
    ((∃ t : ℕ, 1 ≤ t ∧ t ≤ n - 1 ∧
        C.card = n.factorial / t.factorial ∧ codeMinKendallDist C = t.choose 2 + 1) ∨
     (∃ t : ℕ, 2 ≤ t ∧ t ≤ n ∧
        n.factorial / t.factorial < C.card ∧ C.card < n.factorial / (t - 1).factorial ∧
        codeMinKendallDist C = t.choose 2))

/-- Unfolding equation for `IsKendallMDSCode`. -/
theorem isKendallMDSCode_def {n : ℕ} (C : Finset (Perm (Fin n))) :
    IsKendallMDSCode C =
      (2 ≤ C.card ∧
        ((∃ t : ℕ, 1 ≤ t ∧ t ≤ n - 1 ∧
            C.card = n.factorial / t.factorial ∧ codeMinKendallDist C = t.choose 2 + 1) ∨
         (∃ t : ℕ, 2 ≤ t ∧ t ≤ n ∧
            n.factorial / t.factorial < C.card ∧ C.card < n.factorial / (t - 1).factorial ∧
            codeMinKendallDist C = t.choose 2))) := by rfl

/-- Characterization of `IsKendallMDSCode C`. -/
@[simp, grind =]
theorem isKendallMDSCode_iff {n : ℕ} {C : Finset (Perm (Fin n))} :
    IsKendallMDSCode C ↔
      2 ≤ C.card ∧
        ((∃ t : ℕ, 1 ≤ t ∧ t ≤ n - 1 ∧
            C.card = n.factorial / t.factorial ∧ codeMinKendallDist C = t.choose 2 + 1) ∨
         (∃ t : ℕ, 2 ≤ t ∧ t ≤ n ∧
            n.factorial / t.factorial < C.card ∧ C.card < n.factorial / (t - 1).factorial ∧
            codeMinKendallDist C = t.choose 2)) := by rfl

/-- Every $t$-balanced code `C` has exact minimum distance `codeMinKendallDist C = t.choose 2 + 1`.
-/
theorem codeMinKendallDist_eq_choose_add_one {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) :
    codeMinKendallDist C = t.choose 2 + 1 := by
  have hlt := hC.lt_length
  rcases isTBalancedCode_iff.mp hC with ⟨-, ht₁, -, hdist, hcard⟩
  have hle := codeMinKendallDist_le_choose_two_add_one_of_eq_factorial_div ht₁ (by omega) hcard
  omega

/-- Every $t$-balanced code is a Kendall-$\tau$ MDS code. -/
theorem IsTBalancedCode.isKendallMDSCode {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) : IsKendallMDSCode C := by
  have hlt := hC.lt_length
  have hd := codeMinKendallDist_eq_choose_add_one hC
  rcases isTBalancedCode_iff.mp hC with ⟨h2, ht₁, -, -, hcard⟩
  exact isKendallMDSCode_iff.mpr ⟨h2, Or.inl ⟨t, ht₁, by omega, hcard, hd⟩⟩

private lemma lt_of_factorial_div_lt {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hlt : n.factorial / a.factorial < n.factorial / b.factorial) : b < a := by
  by_contra hge
  rw [not_lt] at hge
  have hdiv : n.factorial / b.factorial ≤ n.factorial / a.factorial := by
    have ha_eq : n.factorial = (n.factorial / a.factorial) * a.factorial :=
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial ha)).symm
    have hb_eq : n.factorial = (n.factorial / b.factorial) * b.factorial :=
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial hb)).symm
    have hfac_le : a.factorial ≤ b.factorial := Nat.factorial_le hge
    have hmul : (n.factorial / b.factorial) * a.factorial ≤
        (n.factorial / a.factorial) * a.factorial := by
      calc (n.factorial / b.factorial) * a.factorial
          ≤ (n.factorial / b.factorial) * b.factorial :=
            Nat.mul_le_mul_left _ hfac_le
        _ = (n.factorial / a.factorial) * a.factorial := hb_eq.symm.trans ha_eq
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos a)
  omega

private lemma eq_of_factorial_div_eq {n a b : ℕ} (ha₁ : 1 ≤ a) (hb₁ : 1 ≤ b)
    (ha : a ≤ n) (hb : b ≤ n) (heq : n.factorial / a.factorial = n.factorial / b.factorial) :
    a = b := by
  have ha_eq : n.factorial = (n.factorial / a.factorial) * a.factorial :=
    (Nat.div_mul_cancel (Nat.factorial_dvd_factorial ha)).symm
  have hb_eq : n.factorial = (n.factorial / b.factorial) * b.factorial :=
    (Nat.div_mul_cancel (Nat.factorial_dvd_factorial hb)).symm
  have hpos : 0 < n.factorial / b.factorial :=
    Nat.div_pos (Nat.factorial_le hb) (Nat.factorial_pos b)
  have hfac_eq : a.factorial = b.factorial := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc (n.factorial / b.factorial) * a.factorial
        = (n.factorial / a.factorial) * a.factorial := by rw [heq]
      _ = (n.factorial / b.factorial) * b.factorial := ha_eq.symm.trans hb_eq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hlt_fac : a.factorial < b.factorial := by
      calc a.factorial < (a + 1) * a.factorial := by nlinarith [Nat.factorial_pos a]
        _ = (a + 1).factorial := (Nat.factorial_succ a).symm
        _ ≤ b.factorial := Nat.factorial_le hlt
    omega
  · rfl
  · have hlt_fac : b.factorial < a.factorial := by
      calc b.factorial < (b + 1) * b.factorial := by nlinarith [Nat.factorial_pos b]
        _ = (b + 1).factorial := (Nat.factorial_succ b).symm
        _ ≤ a.factorial := Nat.factorial_le hgt
    omega

/-- When `1 ≤ t ≤ n - 1` and `C.card = n! / t!`, `C` is a Kendall-$\tau$ MDS code if and only if
`C` is $t$-balanced. -/
theorem isKendallMDSCode_iff_isTBalancedCode_of_card_eq_factorial_div {n t : ℕ}
    (ht₁ : 1 ≤ t) (htn : t ≤ n - 1) {C : Finset (Perm (Fin n))}
    (hcard : C.card = n.factorial / t.factorial) :
    IsKendallMDSCode C ↔ IsTBalancedCode t C := by
  constructor
  · intro hMDS
    rcases isKendallMDSCode_iff.mp hMDS with ⟨h2, ⟨s, hs₁, hsn, hcards, hds⟩ |
      ⟨s, hs₂, hsn, hlt₁, hlt₂, -⟩⟩
    · have hst : s = t := eq_of_factorial_div_eq hs₁ ht₁ (by omega) (by omega)
        (hcards.symm.trans hcard)
      subst hst
      exact isTBalancedCode_iff.mpr ⟨h2, hs₁, by omega, by omega, hcard⟩
    · rw [hcard] at hlt₁ hlt₂
      have h1 := lt_of_factorial_div_lt hsn (by omega) hlt₁
      have h2' := lt_of_factorial_div_lt (by omega) (by omega) hlt₂
      omega
  · exact IsTBalancedCode.isKendallMDSCode

end TBalancedAndMDS

section CubeAnticodeAndAlternatingGroup

/-- The cube anticode $\mathcal{A}_{n - t} = \{\sigma \in \mathfrak{S}_n \mid \forall i \ge t,
\sigma(i) = i\}$ of length `t`. -/
def cubeAnticode (n t : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦ ∀ i : Fin n, t ≤ i.val → σ i = i

/-- Unfolding equation for `cubeAnticode`. -/
theorem cubeAnticode_def (n t : ℕ) :
    cubeAnticode n t =
      Finset.univ.filter fun σ : Perm (Fin n) ↦ ∀ i : Fin n, t ≤ i.val → σ i = i := by rfl

/-- Membership characterization for `cubeAnticode n t`. -/
@[simp, grind =]
theorem mem_cubeAnticode_iff {n t : ℕ} {σ : Perm (Fin n)} :
    σ ∈ cubeAnticode n t ↔ ∀ i : Fin n, t ≤ i.val → σ i = i := by
  simp [cubeAnticode_def]

/-- For `t ≤ n`, the cube anticode `cubeAnticode n t` has cardinality `t!`. -/
theorem card_cubeAnticode {n t : ℕ} (ht : t ≤ n) : (cubeAnticode n t).card = t.factorial := by
  classical
  let emb : Fin t ↪ Fin n := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  let f : Perm (Fin t) → Perm (Fin n) := fun τ ↦ τ.viaEmbedding emb
  have hf_inj : Function.Injective f := by
    intro τ₁ τ₂ h
    ext x
    have hx := congrFun (congrArg DFunLike.coe h) (emb x)
    dsimp only [f] at hx
    rw [viaEmbedding_apply, viaEmbedding_apply] at hx
    exact congrArg Fin.val (emb.injective hx)
  have himg : cubeAnticode n t = Finset.univ.map ⟨f, hf_inj⟩ := by
    ext σ
    simp only [mem_cubeAnticode_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hσ
      have hlt : ∀ x : Fin t, (σ (emb x)).val < t := by
        intro x
        by_contra hge
        rw [not_lt] at hge
        have hfix := hσ (σ (emb x)) hge
        have hinj : emb x = σ (emb x) := σ.injective hfix.symm
        have hv : (emb x).val = (σ (emb x)).val := congrArg Fin.val hinj
        have hemb : (emb x).val < t := x.isLt
        omega
      let τ : Perm (Fin t) := Equiv.ofBijective
        (fun x ↦ ⟨(σ (emb x)).val, hlt x⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
          have hv : (σ (emb x)).val = (σ (emb y)).val := congrArg (Fin.val : Fin t → ℕ) hxy
          exact emb.injective (σ.injective (Fin.ext hv)))
      refine ⟨τ, ?_⟩
      ext i
      by_cases hi : i.val < t
      · have hi' : i = emb ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hi']
        dsimp only [f]
        rw [viaEmbedding_apply]
        rfl
      · have hge : t ≤ i.val := not_lt.mp hi
        rw [hσ i hge]
        dsimp only [f]
        rw [viaEmbedding_apply_of_notMem]
        rintro ⟨x, hx⟩
        have := congrArg Fin.val hx
        simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
        omega
    · rintro ⟨τ, rfl⟩ i hi
      dsimp only [f]
      apply viaEmbedding_apply_of_notMem
      rintro ⟨x, hx⟩
      have := congrArg Fin.val hx
      simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
      omega
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Any two permutations in `cubeAnticode n t` (`t ≤ n`) have Kendall-$\tau$ distance at most
$\binom{t}{2}$. -/
theorem kendallTauDist_le_of_mem_cubeAnticode {n t : ℕ} (ht : t ≤ n)
    {σ τ : Perm (Fin n)} (hσ : σ ∈ cubeAnticode n t) (hτ : τ ∈ cubeAnticode n t) :
    kendallTauDist σ τ ≤ t.choose 2 := by
  classical
  set ρ : Perm (Fin n) := τ⁻¹ * σ
  have hρ_fix : ∀ i : Fin n, t ≤ i.val → ρ i = i := fun i hi ↦ by
    have hσi : σ i = i := mem_cubeAnticode_iff.mp hσ i hi
    have hτi : τ⁻¹ i = i := by
      rw [Perm.inv_def]
      exact τ.symm_apply_eq.mpr (mem_cubeAnticode_iff.mp hτ i hi).symm
    dsimp only [ρ]
    rw [Perm.mul_apply, hσi, hτi]
  have hρ_lt : ∀ i : Fin n, i.val < t → (ρ i).val < t := fun i hi ↦ by
    by_contra hge
    rw [not_lt] at hge
    have h1 := ρ.injective (hρ_fix (ρ i) hge)
    rw [h1] at hge
    omega
  rw [kendallTauDist_eq_card_inversions, Finset.inversions_univ]
  let f : Fin t × Fin t ↪ Fin n × Fin n :=
    ⟨fun q ↦ (Fin.castLE ht q.1, Fin.castLE ht q.2), fun q₁ q₂ h ↦
      Prod.ext (Fin.castLE_injective ht (Prod.ext_iff.mp h).1)
        (Fin.castLE_injective ht (Prod.ext_iff.mp h).2)⟩
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1) ⊆
      (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).map f := by
    intro ⟨x, y⟩ hxy
    rcases (Finset.mem_filter.mp hxy).2 with ⟨hxlt, hρ⟩
    have hy : y.val < t := by
      by_contra hge
      rw [not_lt] at hge
      rw [hρ_fix y hge] at hρ
      by_cases hx : x.val < t
      · have hρx := hρ_lt x hx
        have hlt : (ρ x).val < y.val := lt_of_lt_of_le hρx hge
        exact absurd (Fin.lt_def.mp hρ) (not_lt.mpr hlt.le)
      · rw [not_lt] at hx
        rw [hρ_fix x hx] at hρ
        exact lt_asymm hxlt hρ
    have hx : x.val < t := lt_trans (Fin.lt_def.mp hxlt) hy
    refine Finset.mem_map.mpr ⟨(⟨x.val, hx⟩, ⟨y.val, hy⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Fin.lt_def.mp hxlt)⟩, ?_⟩
    ext <;> rfl
  have hle : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1).card ≤
      (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).card := by
    calc _ ≤ ((Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).map f).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).card := Finset.card_map _
  have hchoose : (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).card = t.choose 2 := by
    have hcard : (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2).card =
        (Finset.univ.filter fun q : Fin t × Fin t ↦
          q.1 < q.2 ∧ (Fin.revPerm : Perm (Fin t)) q.2 < (Fin.revPerm : Perm (Fin t)) q.1).card :=
        by
      congr 1; ext q
      simp [Fin.revPerm_apply, Fin.rev_lt_rev]
    rw [hcard, ← Finset.inversions_univ, ← kendallWeight_eq_card_inversions, kendallWeight_def,
      kendallTauDist_comm, kendallTauDist_one_revPerm]
  exact le_trans hle (le_of_eq hchoose)

/-- Exact diameter of `cubeAnticode n t` (`t ≤ n`): `t.choose 2` is the greatest pairwise
`kendallTauDist` among elements of `cubeAnticode n t`. -/
theorem isGreatest_kendallTauDist_cubeAnticode {n t : ℕ} (ht : t ≤ n) :
    IsGreatest
      {d : ℕ | ∃ σ ∈ cubeAnticode n t, ∃ τ ∈ cubeAnticode n t, kendallTauDist σ τ = d}
      (t.choose 2) := by
  classical
  let emb : Fin t ↪ Fin n := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  let ρ : Perm (Fin n) := (Fin.revPerm : Perm (Fin t)).viaEmbedding emb
  have h1 : (1 : Perm (Fin n)) ∈ cubeAnticode n t := mem_cubeAnticode_iff.mpr fun _ _ ↦ rfl
  have hρ : ρ ∈ cubeAnticode n t := by
    refine mem_cubeAnticode_iff.mpr fun i hi ↦ ?_
    dsimp only [ρ]
    apply viaEmbedding_apply_of_notMem
    rintro ⟨x, hx⟩
    have := congrArg Fin.val hx
    simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE] at this
    omega
  refine ⟨⟨ρ, hρ, 1, h1, ?_⟩, ?_⟩
  · rw [← kendallWeight_def, kendallWeight_eq_card_inversions, Finset.inversions_univ]
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1).card =
        (Finset.univ.inversions ⇑(Fin.revPerm : Perm (Fin t))).card := by
      rw [Finset.inversions_univ, eq_comm]
      refine Finset.card_bij (fun q _ ↦ (emb q.1, emb q.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rcases (Finset.mem_filter.mp hab).2 with ⟨hab_lt, hrev_lt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (Fin.lt_def.mp hab_lt), ?_⟩
        dsimp only [ρ]
        rw [viaEmbedding_apply, viaEmbedding_apply]
        exact Fin.lt_def.mpr (Fin.lt_def.mp hrev_lt)
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        exact Prod.ext (emb.injective (Prod.ext_iff.mp h).1)
          (emb.injective (Prod.ext_iff.mp h).2)
      · intro ⟨x, y⟩ hxy
        rcases (Finset.mem_filter.mp hxy).2 with ⟨hxlt, hρlt⟩
        dsimp only at hxlt hρlt
        have hy : y.val < t := by
          by_contra hge
          rw [not_lt] at hge
          rw [mem_cubeAnticode_iff.mp hρ y hge] at hρlt
          by_cases hx : x.val < t
          · have hx_emb : x = emb ⟨x.val, hx⟩ := Fin.ext rfl
            have hval : (ρ x).val < t := by
              rw [hx_emb]; dsimp only [ρ]; rw [viaEmbedding_apply]; exact (Fin.revPerm _).isLt
            exact absurd (Fin.lt_def.mp hρlt) (by omega)
          · rw [mem_cubeAnticode_iff.mp hρ x (not_lt.mp hx)] at hρlt
            exact lt_asymm hxlt hρlt
        have hx : x.val < t := lt_trans (Fin.lt_def.mp hxlt) hy
        refine ⟨(⟨x.val, hx⟩, ⟨y.val, hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (Fin.lt_def.mp hxlt), ?_⟩, by ext <;> rfl⟩
        simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
        exact Fin.lt_def.mpr (Fin.lt_def.mp hxlt)
    rw [hbij, ← kendallWeight_eq_card_inversions, kendallWeight_def, kendallTauDist_comm,
      kendallTauDist_one_revPerm]
  · rintro _ ⟨σ, hσ, τ, hτ, rfl⟩
    exact kendallTauDist_le_of_mem_cubeAnticode ht hσ hτ

/-- Code-anticode derivation of the averaging bound via `cubeAnticode n t`: if `t ≤ n` and
`t.choose 2 < codeMinKendallDist C`, then `C.card * (cubeAnticode n t).card ≤ n.factorial`. -/
theorem card_mul_card_cubeAnticode_le_factorial {n t : ℕ} (ht : t ≤ n)
    {C : Finset (Perm (Fin n))} (hdist : t.choose 2 < codeMinKendallDist C) :
    C.card * (cubeAnticode n t).card ≤ n.factorial := by
  classical
  set P : Finset (Perm (Fin n) × Perm (Fin n)) := C ×ˢ cubeAnticode n t
  have hinj : Set.InjOn (fun q : Perm (Fin n) × Perm (Fin n) ↦ q.1 * q.2) P := by
    rintro ⟨α₁, ρ₁⟩ h₁ ⟨α₂, ρ₂⟩ h₂ hmul
    dsimp only at hmul
    by_cases hα : α₁ = α₂
    · subst hα
      exact Prod.ext rfl (mul_left_cancel hmul)
    · exfalso
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨hα₁, hρ₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨hα₂, hρ₂⟩
      dsimp only at hα₁ hρ₁ hα₂ hρ₂
      have heq : α₁ = α₂ * (ρ₂ * ρ₁⁻¹) := by
        calc α₁ = α₁ * ρ₁ * ρ₁⁻¹ := by group
          _ = α₂ * ρ₂ * ρ₁⁻¹ := by rw [hmul]
          _ = α₂ * (ρ₂ * ρ₁⁻¹) := by group
      have hmem_prod : ρ₂ * ρ₁⁻¹ ∈ cubeAnticode n t := by
        refine mem_cubeAnticode_iff.mpr fun i hi ↦ ?_
        have h1 : ρ₁⁻¹ i = i := by
          rw [Perm.inv_def]
          exact ρ₁.symm_apply_eq.mpr (mem_cubeAnticode_iff.mp hρ₁ i hi).symm
        rw [Perm.mul_apply, h1, mem_cubeAnticode_iff.mp hρ₂ i hi]
      have h1_mem : (1 : Perm (Fin n)) ∈ cubeAnticode n t := mem_cubeAnticode_iff.mpr fun _ _ ↦ rfl
      have hle_diam : kendallTauDist α₁ α₂ ≤ t.choose 2 := by
        have hinv : kendallTauDist α₁ α₂ = kendallTauDist (ρ₂ * ρ₁⁻¹) 1 := by
          calc kendallTauDist α₁ α₂
              = kendallTauDist (α₂ * (ρ₂ * ρ₁⁻¹)) (α₂ * 1) := by rw [heq, mul_one]
            _ = kendallTauDist (ρ₂ * ρ₁⁻¹) 1 := kendallTauDist_mul_left α₂ _ _
        rw [hinv]
        exact kendallTauDist_le_of_mem_cubeAnticode ht hmem_prod h1_mem
      have hgt := lt_of_lt_of_le hdist (codeMinKendallDist_le_of_ne hα₁ hα₂ hα)
      omega
  calc C.card * (cubeAnticode n t).card
      = (C ×ˢ cubeAnticode n t).card := (Finset.card_product C (cubeAnticode n t)).symm
    _ = ((C ×ˢ cubeAnticode n t).image fun q ↦ q.1 * q.2).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The alternating group $A_n$ as a finite subset of `Perm (Fin n)`. -/
def alternatingGroupCode (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦ sign σ = 1

/-- Unfolding equation for `alternatingGroupCode`. -/
theorem alternatingGroupCode_def (n : ℕ) :
    alternatingGroupCode n =
      Finset.univ.filter fun σ : Perm (Fin n) ↦ sign σ = 1 := by rfl

/-- Membership in `alternatingGroupCode n` coincides with membership in `alternatingGroup (Fin n)`.
-/
@[simp, grind =]
theorem mem_alternatingGroupCode_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ alternatingGroupCode n ↔ σ ∈ alternatingGroup (Fin n) := by
  simp [alternatingGroupCode_def, mem_alternatingGroup]

/-- For `2 ≤ n`, `alternatingGroupCode n` has cardinality `n! / 2`. -/
theorem card_alternatingGroupCode {n : ℕ} (hn : 2 ≤ n) :
    (alternatingGroupCode n).card = n.factorial / 2 := by
  classical
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have heq : (alternatingGroupCode n).card = Fintype.card (alternatingGroup (Fin n)) := by
    rw [alternatingGroupCode_def, Fintype.card_subtype]
    congr 1; ext σ
    simp [mem_alternatingGroup]
  rw [heq, card_alternatingGroup, Fintype.card_fin]

/-- For `3 ≤ n`, `alternatingGroupCode n` is a $2$-balanced code (`|A_n| = n! / 2` and
`codeMinKendallDist (alternatingGroupCode n) = 2`). -/
theorem isTBalancedCode_two_alternatingGroupCode {n : ℕ} (hn : 3 ≤ n) :
    IsTBalancedCode 2 (alternatingGroupCode n) := by
  have hcard : (alternatingGroupCode n).card = n.factorial / 2 :=
    card_alternatingGroupCode (by omega)
  have h2 : 2 ≤ (alternatingGroupCode n).card := by
    have hdiv : 2 ≤ n.factorial / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : 4 ≤ n.factorial := by
        calc 4 ≤ 6 := by norm_num
          _ = Nat.factorial 3 := by decide
          _ ≤ n.factorial := Nat.factorial_le hn
      linarith
    omega
  refine isTBalancedCode_iff.mpr ⟨h2, by omega, by omega, ?_, by simpa using hcard⟩
  have hch : (2 : ℕ).choose 2 = 1 := by decide
  rw [hch, Nat.lt_iff_add_one_le, le_codeMinKendallDist_iff h2 2]
  intro σ hσ τ hτ hne
  have hσ_mem : σ ∈ alternatingGroup (Fin n) := mem_alternatingGroupCode_iff.mp hσ
  have hτ_mem : τ ∈ alternatingGroup (Fin n) := mem_alternatingGroupCode_iff.mp hτ
  have hdist_pos : 1 ≤ kendallTauDist σ τ :=
    Nat.pos_of_ne_zero (mt kendallTauDist_eq_zero_iff.mp hne)
  have hprod_mem : τ⁻¹ * σ ∈ alternatingGroup (Fin n) :=
    (alternatingGroup (Fin n)).mul_mem ((alternatingGroup (Fin n)).inv_mem hτ_mem) hσ_mem
  have heven : Even (kendallWeight (τ⁻¹ * σ)) :=
    (mem_alternatingGroup_iff_even_kendallWeight (τ⁻¹ * σ)).mp hprod_mem
  have hdist_eq : kendallTauDist σ τ = kendallWeight (τ⁻¹ * σ) := by
    rw [kendallTauDist_eq_card_inversions, kendallWeight_eq_card_inversions]
  rw [hdist_eq] at hdist_pos ⊢
  rcases heven with ⟨m, hm⟩
  omega

end CubeAnticodeAndAlternatingGroup

end Papers.arxiv_2405_14228

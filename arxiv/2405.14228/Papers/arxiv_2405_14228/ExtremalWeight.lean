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

/-!
# Extremal Kendall-$\tau$ Weight Bounds and Suffix Puncturing (`arXiv:2405.14228v1`)

This module formalizes the extremal Kendall-$\tau$ weight bound and its repaired equality
characterization from Section 4 (`lines 380–405`) of Benjamin Jany and Alberto Ravagnani,
*$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`), together with the
suffix restriction `tailPerm` (and its identification with $S$-puncturing onto
$\{p, \dots, n - 1\}$) used in the non-existence proof for $t \ge 3$.

## Main declarations

* `Papers.arxiv_2405_14228.kendallWeight_le_choose_two_add_one_of_apply_zero_le_last`,
  `Papers.arxiv_2405_14228.kendallWeight_eq_choose_two_add_one_iff`,
  `Papers.arxiv_2405_14228.not_strictAnti_last_of_kendallWeight_eq_fin_three`,
  `Papers.arxiv_2405_14228.not_strictAnti_last_of_kendallWeight_eq_fin_four`:
  the extremal weight bound $w_\mathrm{K}(\sigma) \le \binom{n - 1}{2} + 1$, its sharp equality
  characterization requiring strict decrease on the interior positions $1 \le i < n - 2$
  ($1 < i < n - 1$ in $1$-based notation), and the `Fin 3` and `Fin 4` counterexamples to the
  unguarded endpoint `i = n - 2` (`i = n - 1` in $1$-based notation).
* `Papers.arxiv_2405_14228.tailPerm`,
  `Papers.arxiv_2405_14228.kendallTauDist_tailPerm`,
  `Papers.arxiv_2405_14228.kendallWeight_tailPerm`,
  `Papers.arxiv_2405_14228.tailIndexSet`,
  `Papers.arxiv_2405_14228.puncturePerm_tailIndexSet_eq_tailPerm`:
  suffix restriction of permutations fixing all coordinates `< p`, preservation of Kendall-$\tau$
  distance and weight, and canonical identification with `puncturePerm (tailIndexSet n p)`.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 4, `lines 380–405` &
  `lines 437–466`):
  - Lemma (`\label{lem:emo}`, `lines 384–404`):
    `kendallWeight_le_choose_two_add_one_of_apply_zero_le_last`,
    `kendallWeight_eq_choose_two_add_one_iff`,
    `not_strictAnti_last_of_kendallWeight_eq_fin_three`,
    `not_strictAnti_last_of_kendallWeight_eq_fin_four`
  - Suffix puncturing $\sigma|_{[n] \setminus [n - t - 1]}$ (`lines 437–442, 451, 464–466`):
    `tailPerm`, `kendallTauDist_tailPerm`, `kendallWeight_tailPerm`, `tailIndexSet`,
    `puncturePerm_tailIndexSet_eq_tailPerm`

## Formalization Notes

* Lemma `\label{lem:emo}` (`line 388` and proof `line 403`): characterizes equality
  $w_\mathrm{K}(\sigma) = \binom{n - 1}{2} + 1$ by $\sigma(n) = s$ and $\sigma(i) > \sigma(i + 1)$
  for $1 < i < n$. Whenever $n \ge 3$ and $2 \le s \le n - 1$, $\sigma(n - 1) = 1 < s = \sigma(n)$
  violates $i = n - 1$ (`not_strictAnti_last_of_kendallWeight_eq_fin_three`,
  `not_strictAnti_last_of_kendallWeight_eq_fin_four`). The sharp condition restricts strict
  decrease to $1 < i < n - 1$ (`1 ≤ i.val` and `i.val + 2 < n`).
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section WeightExtremal

private lemma card_pair_lt_fin_local (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card = m.choose 2 := by
  have hrev : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2) =
      Finset.univ.inversions ⇑(Fin.revPerm : Perm (Fin m)) := by
    ext p
    simp [Finset.inversions_univ, Fin.revPerm_apply, Fin.rev_lt_rev]
  rw [hrev, ← kendallWeight_eq_card_inversions, kendallWeight_def, kendallTauDist_comm,
    kendallTauDist_one_revPerm]

private lemma kendallWeight_eq_choose_two_iff_forall_succ_lt {m : ℕ} (ρ : Perm (Fin m)) :
    kendallWeight ρ = m.choose 2 ↔
      ∀ i : Fin m, ∀ hi : i.val + 1 < m, ρ ⟨i.val + 1, hi⟩ < ρ i := by
  rw [kendallWeight_eq_card_inversions, Finset.inversions_univ]
  have hsub : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1) ⊆
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
  constructor
  · intro heq i hi
    have hfull : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1) =
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [heq, card_pair_lt_fin_local])
    have hp : (i, ⟨i.val + 1, hi⟩) ∈
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩
    rw [← hfull, Finset.mem_filter] at hp
    exact hp.2.2
  · intro hstep
    have hpair : ∀ d : ℕ, ∀ a b : Fin m, b.val - a.val = d → a < b → ρ b < ρ a := by
      intro d
      induction d with
      | zero =>
        intro a b hba hab
        have := Fin.lt_def.mp hab
        omega
      | succ d ih =>
        intro a b hba hab
        have hab_val := Fin.lt_def.mp hab
        by_cases hd0 : d = 0
        · have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hb_eq]
          exact hstep a (by omega)
        · let mid : Fin m := ⟨a.val + 1, by omega⟩
          have h1 : ρ mid < ρ a := hstep a (by omega)
          have h2 : ρ b < ρ mid := ih mid b (by dsimp [mid]; omega)
            (Fin.lt_def.mpr (by dsimp [mid]; omega))
          exact lt_trans h2 h1
    have hfull : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ ρ p.2 < ρ p.1) =
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, hpair (b.val - a.val) a b rfl hab⟩⟩
    rw [hfull, card_pair_lt_fin_local]

private lemma kendallWeight_emo_decompose {m s : ℕ} (hs₁ : 1 ≤ s)
    {σ : Perm (Fin (m + 2))} (h0 : (σ 0).val = s)
    (hlast : s - 1 ≤ (σ (Fin.last (m + 1))).val) :
    let τ : Perm (Fin (m + 1)) := punctureErase 0 σ
    let ρ : Perm (Fin m) := punctureErase (Fin.last m) τ
    kendallWeight σ = kendallWeight ρ + (m - (τ (Fin.last m)).val) + s ∧
      s - 1 ≤ (τ (Fin.last m)).val ∧
      ((τ (Fin.last m)).val = s - 1 ↔ (σ (Fin.last (m + 1))).val = s - 1) ∧
      ((∀ i : Fin m, ∀ hi : i.val + 1 < m, ρ ⟨i.val + 1, hi⟩ < ρ i) ↔
        ∀ i : Fin (m + 2), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 2,
          σ ⟨i.val + 1, by omega⟩ < σ i) := by
  intro τ ρ
  have hwτ : kendallWeight σ = kendallWeight τ + s := by
    have hle := val_apply_zero_le_kendallWeight σ
    have hw := kendallWeight_punctureErase_zero σ
    dsimp [τ]
    omega
  have hwρ : kendallWeight τ = kendallWeight ρ + (m - (τ (Fin.last m)).val) := by
    have hle := sub_val_apply_last_le_kendallWeight τ
    have hw := kendallWeight_punctureErase_last τ
    dsimp [ρ]
    omega
  have hτlast_val : (τ (Fin.last m)).val =
      if σ (Fin.last (m + 1)) < σ 0 then (σ (Fin.last (m + 1))).val
      else (σ (Fin.last (m + 1))).val - 1 := by
    change (punctureErase 0 σ (Fin.last m)).val = _
    rw [punctureErase_apply, val_psiMap]
    simp only [Fin.succAbove_zero, Fin.succ_last, Nat.succ_eq_add_one]
    by_cases hlt : σ (Fin.last (m + 1)) < σ 0 <;> simp [hlt]
  have hne_0_last : σ (Fin.last (m + 1)) ≠ σ 0 :=
    σ.injective.ne (Fin.ne_of_val_ne (by simp))
  have hne_val : (σ (Fin.last (m + 1))).val ≠ s := by
    intro hc
    exact hne_0_last (Fin.ext (hc.trans h0.symm))
  have hsτ : s - 1 ≤ (τ (Fin.last m)).val := by
    rw [hτlast_val]
    split_ifs with hlt
    · exact hlast
    · have hgt : s < (σ (Fin.last (m + 1))).val := by
        rw [Fin.lt_def, h0] at hlt
        omega
      omega
  have hiff_last : (τ (Fin.last m)).val = s - 1 ↔ (σ (Fin.last (m + 1))).val = s - 1 := by
    rw [hτlast_val]
    split_ifs with hlt
    · rfl
    · have hgt : s < (σ (Fin.last (m + 1))).val := by
        rw [Fin.lt_def, h0] at hlt
        omega
      omega
  have hiff_dec : (∀ i : Fin m, ∀ hi : i.val + 1 < m, ρ ⟨i.val + 1, hi⟩ < ρ i) ↔
      ∀ i : Fin (m + 2), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 2,
        σ ⟨i.val + 1, by omega⟩ < σ i := by
    have hρ_lt : ∀ a b : Fin m, ρ a < ρ b ↔
        σ ⟨a.val + 1, by omega⟩ < σ ⟨b.val + 1, by omega⟩ := by
      intro a b
      change punctureErase (Fin.last m) τ a < punctureErase (Fin.last m) τ b ↔ _
      rw [punctureErase_lt_iff]
      change punctureErase 0 σ ((Fin.last m).succAbove a) <
          punctureErase 0 σ ((Fin.last m).succAbove b) ↔ _
      rw [punctureErase_lt_iff]
      simp only [Fin.succAbove_last, Fin.succAbove_zero]
      rfl
    constructor
    · intro hρ i hi₁ hi₂
      have hi_lt : i.val - 1 < m := by omega
      have hsucc_lt : (i.val - 1) + 1 < m := by omega
      have hstep := hρ ⟨i.val - 1, hi_lt⟩ hsucc_lt
      rw [hρ_lt] at hstep
      have hL : (⟨(i.val - 1) + 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hR : (⟨(i.val - 1) + 1, by omega⟩ : Fin (m + 2)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [hL, hR] at hstep
    · intro hσ i hi
      have hi1 : 1 ≤ (⟨i.val + 1, by omega⟩ : Fin (m + 2)).val := by dsimp; omega
      have hi2 : (⟨i.val + 1, by omega⟩ : Fin (m + 2)).val + 2 < m + 2 := by dsimp; omega
      have hstep := hσ ⟨i.val + 1, by omega⟩ hi1 hi2
      rw [hρ_lt]
      exact hstep
  exact ⟨by omega, hsτ, hiff_last, hiff_dec⟩

/-- Extremal Kendall-$\tau$ weight upper bound: if `1 ≤ s ≤ n - 1` and `σ : Perm (Fin n)` satisfies
`(σ ⟨0, _⟩).val = s` (`σ(1) = s + 1` in $1$-based notation) and `s - 1 ≤ (σ ⟨n - 1, _⟩).val`
(`σ(n) ≥ s`), then `kendallWeight σ ≤ (n - 1).choose 2 + 1`. -/
theorem kendallWeight_le_choose_two_add_one_of_apply_zero_le_last {n s : ℕ}
    (hs₁ : 1 ≤ s) (hsn : s ≤ n - 1) {σ : Perm (Fin n)}
    (h0 : (σ ⟨0, by omega⟩).val = s)
    (hlast : s - 1 ≤ (σ ⟨n - 1, by omega⟩).val) :
    kendallWeight σ ≤ (n - 1).choose 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0' : (σ 0).val = s := h0
  have hlast' : s - 1 ≤ (σ (Fin.last (m + 1))).val := by
    simpa [Fin.last] using hlast
  obtain ⟨hw_eq, hsτ, -, -⟩ := kendallWeight_emo_decompose hs₁ h0' hlast'
  set τ : Perm (Fin (m + 1)) := punctureErase 0 σ
  set ρ : Perm (Fin m) := punctureErase (Fin.last m) τ
  have hρ_le : kendallWeight ρ ≤ m.choose 2 := kendallWeight_le_choose_two ρ
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hm2 : m + 2 - 1 = m + 1 := rfl
  rw [hm2, hchoose]
  omega

/-- Repaired equality characterization for the extremal Kendall-$\tau$ weight bound: under
`1 ≤ s ≤ n - 1`, `(σ ⟨0, _⟩).val = s`, and `s - 1 ≤ (σ ⟨n - 1, _⟩).val`, equality
`kendallWeight σ = (n - 1).choose 2 + 1` holds if and only if `(σ ⟨n - 1, _⟩).val = s - 1` and `σ`
is strictly decreasing on the interior positions `1 ≤ i.val` with `i.val + 2 < n` (`1 < i < n - 1`
in $1$-based notation). -/
theorem kendallWeight_eq_choose_two_add_one_iff {n s : ℕ}
    (hs₁ : 1 ≤ s) (hsn : s ≤ n - 1) {σ : Perm (Fin n)}
    (h0 : (σ ⟨0, by omega⟩).val = s)
    (hlast : s - 1 ≤ (σ ⟨n - 1, by omega⟩).val) :
    kendallWeight σ = (n - 1).choose 2 + 1 ↔
      (σ ⟨n - 1, by omega⟩).val = s - 1 ∧
        ∀ i : Fin n, 1 ≤ i.val → ∀ hi : i.val + 2 < n, σ ⟨i.val + 1, by omega⟩ < σ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0' : (σ 0).val = s := h0
  have hlast' : s - 1 ≤ (σ (Fin.last (m + 1))).val := by
    simpa [Fin.last] using hlast
  obtain ⟨hw_eq, hsτ, hiff_last, hiff_dec⟩ :=
    kendallWeight_emo_decompose hs₁ h0' hlast'
  set τ : Perm (Fin (m + 1)) := punctureErase 0 σ
  set ρ : Perm (Fin m) := punctureErase (Fin.last m) τ
  have hρ_le : kendallWeight ρ ≤ m.choose 2 := kendallWeight_le_choose_two ρ
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hlast_le : (τ (Fin.last m)).val ≤ m := Nat.le_of_lt_succ (τ (Fin.last m)).isLt
  have hsub_le : m - (τ (Fin.last m)).val ≤ m - (s - 1) := Nat.sub_le_sub_left hsτ m
  have hm2 : m + 2 - 1 = m + 1 := rfl
  have heq_iff : kendallWeight σ = (m + 2 - 1).choose 2 + 1 ↔
      kendallWeight ρ = m.choose 2 ∧ (τ (Fin.last m)).val = s - 1 := by
    rw [hw_eq, hm2, hchoose]
    omega
  rw [heq_iff, kendallWeight_eq_choose_two_iff_forall_succ_lt, hiff_last, hiff_dec, and_comm]
  rfl

/-- Counterexample at `n = 3, s = 2` (`σ = [2, 0, 1]`, i.e., `[3, 1, 2]` in $1$-based notation):
`σ` satisfies all hypotheses and attains `kendallWeight σ = (3 - 1).choose 2 + 1 = 2`, yet
`σ 2 < σ 1` (`σ(3) < σ(2)`) fails. -/
theorem not_strictAnti_last_of_kendallWeight_eq_fin_three :
    let σ : Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    (σ ⟨0, by decide⟩).val = 2 ∧
      2 - 1 ≤ (σ ⟨2, by decide⟩).val ∧
      kendallWeight σ = (3 - 1).choose 2 + 1 ∧
      (σ ⟨2, by decide⟩).val = 2 - 1 ∧
      ¬ (σ ⟨2, by decide⟩ < σ ⟨1, by decide⟩) := by
  decide

/-- Counterexample at `n = 4, s = 2` (`σ = [2, 3, 0, 1]`, i.e., `[3, 4, 1, 2]` in $1$-based
notation): `σ` satisfies all hypotheses and attains `kendallWeight σ = (4 - 1).choose 2 + 1 = 4`,
yet `σ 3 < σ 2` (`σ(4) < σ(3)`) fails. -/
theorem not_strictAnti_last_of_kendallWeight_eq_fin_four :
    let σ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    (σ ⟨0, by decide⟩).val = 2 ∧
      2 - 1 ≤ (σ ⟨3, by decide⟩).val ∧
      kendallWeight σ = (4 - 1).choose 2 + 1 ∧
      (σ ⟨3, by decide⟩).val = 2 - 1 ∧
      ¬ (σ ⟨3, by decide⟩ < σ ⟨2, by decide⟩) := by
  decide

end WeightExtremal

section TailPerm

private lemma inv_fix_of_fix {n p : ℕ} {σ : Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) :
    ∀ i : Fin n, i.val < p → σ⁻¹ i = i := by
  intro i hi
  have h := congrArg (fun x ↦ σ⁻¹ x) (hfix i hi)
  simpa using h.symm

private lemma ge_of_fix {n p : ℕ} {σ : Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) {j : Fin n} (hj : p ≤ j.val) :
    p ≤ (σ j).val := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := σ.injective (hfix (σ j) hlt).symm
  have h2 := congrArg Fin.val h1
  omega

/-- Suffix restriction of a permutation `σ : Perm (Fin n)` fixing all coordinates `< p`, where
`p + m = n`, yielding a permutation in `Perm (Fin m)`. -/
def tailPerm {n p m : ℕ} (hpn : p + m = n) (σ : Perm (Fin n))
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) : Perm (Fin m) where
  toFun k := ⟨(σ ⟨p + k.val, by omega⟩).val - p, by
    have h := ge_of_fix hfix (j := ⟨p + k.val, by omega⟩) (by dsimp; omega)
    have hlt := (σ ⟨p + k.val, by omega⟩).isLt
    omega⟩
  invFun y := ⟨(σ⁻¹ ⟨p + y.val, by omega⟩).val - p, by
    have h := ge_of_fix (inv_fix_of_fix hfix) (j := ⟨p + y.val, by omega⟩) (by dsimp; omega)
    have hlt := (σ⁻¹ ⟨p + y.val, by omega⟩).isLt
    omega⟩
  left_inv k := by
    apply Fin.ext
    have hge := ge_of_fix hfix (j := ⟨p + k.val, by omega⟩) (by dsimp; omega)
    have hsub : (⟨p + ((σ ⟨p + k.val, by omega⟩).val - p), by omega⟩ : Fin n) =
        σ ⟨p + k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hsub]
    change (σ⁻¹ (σ ⟨p + k.val, by omega⟩)).val - p = k.val
    rw [Perm.inv_def, Equiv.symm_apply_apply]
    dsimp only
    omega
  right_inv y := by
    apply Fin.ext
    have hge := ge_of_fix (inv_fix_of_fix hfix) (j := ⟨p + y.val, by omega⟩) (by dsimp; omega)
    have hsub : (⟨p + ((σ⁻¹ ⟨p + y.val, by omega⟩).val - p), by omega⟩ : Fin n) =
        σ⁻¹ ⟨p + y.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hsub]
    change (σ (σ⁻¹ ⟨p + y.val, by omega⟩)).val - p = y.val
    rw [Perm.inv_def, Equiv.apply_symm_apply]
    dsimp only
    omega

/-- Underlying natural-number value of `tailPerm hpn σ hfix k`. -/
@[simp, grind =]
theorem val_tailPerm_apply {n p m : ℕ} (hpn : p + m = n) (σ : Perm (Fin n))
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) (k : Fin m) :
    (tailPerm hpn σ hfix k).val = (σ ⟨p + k.val, by omega⟩).val - p := by rfl

/-- Additive shift formula `p + (tailPerm hpn σ hfix k).val = (σ ⟨p + k.val, _⟩).val`. -/
theorem add_val_tailPerm_apply {n p m : ℕ} (hpn : p + m = n) (σ : Perm (Fin n))
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) (k : Fin m) :
    p + (tailPerm hpn σ hfix k).val = (σ ⟨p + k.val, by omega⟩).val := by
  have hge := ge_of_fix hfix (j := ⟨p + k.val, by omega⟩) (by dsimp; omega)
  rw [val_tailPerm_apply]
  omega

/-- `tailPerm` sends the identity permutation to the identity permutation. -/
@[simp, grind =]
theorem tailPerm_one {n p m : ℕ} (hpn : p + m = n) :
    tailPerm hpn (1 : Perm (Fin n)) (fun _ _ ↦ rfl) = 1 := by
  ext k
  change (tailPerm hpn (1 : Perm (Fin n)) (fun _ _ ↦ rfl) k).val = ((1 : Perm (Fin m)) k).val
  dsimp only [tailPerm]
  simp

/-- Underlying natural-number value of `(tailPerm hpn σ hfix)⁻¹ y`. -/
theorem inv_tailPerm_apply {n p m : ℕ} (hpn : p + m = n) (σ : Perm (Fin n))
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) (y : Fin m) :
    ((tailPerm hpn σ hfix)⁻¹ y).val = (σ⁻¹ ⟨p + y.val, by omega⟩).val - p := by rfl

private lemma inv_tailPerm_lt_iff {n p m : ℕ} (hpn : p + m = n) (σ : Perm (Fin n))
    (hfix : ∀ i : Fin n, i.val < p → σ i = i) (a b : Fin m) :
    (tailPerm hpn σ hfix)⁻¹ a < (tailPerm hpn σ hfix)⁻¹ b ↔
      σ⁻¹ ⟨p + a.val, by omega⟩ < σ⁻¹ ⟨p + b.val, by omega⟩ := by
  have hge_a := ge_of_fix (inv_fix_of_fix hfix) (j := ⟨p + a.val, by omega⟩) (by dsimp; omega)
  have hge_b := ge_of_fix (inv_fix_of_fix hfix) (j := ⟨p + b.val, by omega⟩) (by dsimp; omega)
  rw [Fin.lt_def, Fin.lt_def, inv_tailPerm_apply, inv_tailPerm_apply]
  omega

/-- `tailPerm` preserves `kendallTauDist` between permutations fixing all coordinates `< p`. -/
theorem kendallTauDist_tailPerm {n p m : ℕ} (hpn : p + m = n) {σ τ : Perm (Fin n)}
    (hσ : ∀ i : Fin n, i.val < p → σ i = i)
    (hτ : ∀ i : Fin n, i.val < p → τ i = i) :
    kendallTauDist (tailPerm hpn σ hσ) (tailPerm hpn τ hτ) = kendallTauDist σ τ := by
  rw [kendallTauDist_eq_card_discordantPairs, kendallTauDist_eq_card_discordantPairs]
  refine Finset.card_bij
    (fun q _ ↦ (⟨p + q.1.val, by omega⟩, ⟨p + q.2.val, by omega⟩)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hne, hltσ, hltτ⟩
    dsimp only at hne hltσ hltτ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro heq
      exact hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    · exact (inv_tailPerm_lt_iff hpn σ hσ a b).mp hltσ
    · exact (inv_tailPerm_lt_iff hpn τ hτ b a).mp hltτ
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have h1' : p + a₁.val = p + a₂.val := congrArg Fin.val h1
    have h2' : p + b₁.val = p + b₂.val := congrArg Fin.val h2
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h1')) (Fin.ext (Nat.add_left_cancel h2'))
  · intro ⟨i, j⟩ hij
    rcases (Finset.mem_filter.mp hij).2 with ⟨hne, hltσ, hltτ⟩
    dsimp only at hne hltσ hltτ
    have hi_ge : p ≤ i.val := by
      by_contra hi
      rw [not_le] at hi
      have hσi : σ⁻¹ i = i := inv_fix_of_fix hσ i hi
      have hτi : τ⁻¹ i = i := inv_fix_of_fix hτ i hi
      by_cases hj : j.val < p
      · have hσj : σ⁻¹ j = j := inv_fix_of_fix hσ j hj
        have hτj : τ⁻¹ j = j := inv_fix_of_fix hτ j hj
        rw [hσi, hσj] at hltσ
        rw [hτi, hτj] at hltτ
        exact lt_asymm hltσ hltτ
      · rw [not_lt] at hj
        have hgeτ := ge_of_fix (inv_fix_of_fix hτ) hj
        rw [hτi, Fin.lt_def] at hltτ
        omega
    have hj_ge : p ≤ j.val := by
      by_contra hj
      rw [not_le] at hj
      have hσj : σ⁻¹ j = j := inv_fix_of_fix hσ j hj
      have hgeσ := ge_of_fix (inv_fix_of_fix hσ) hi_ge
      rw [hσj, Fin.lt_def] at hltσ
      omega
    refine ⟨(⟨i.val - p, by omega⟩, ⟨j.val - p, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro heq
      exact hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    · rw [inv_tailPerm_lt_iff]
      have hi_eq : (⟨p + (i.val - p), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨p + (j.val - p), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hi_eq, hj_eq]
    · rw [inv_tailPerm_lt_iff]
      have hi_eq : (⟨p + (i.val - p), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨p + (j.val - p), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hi_eq, hj_eq]
    · ext <;> dsimp <;> omega

/-- `tailPerm` preserves `kendallWeight` of permutations fixing all coordinates `< p`. -/
theorem kendallWeight_tailPerm {n p m : ℕ} (hpn : p + m = n) {σ : Perm (Fin n)}
    (hσ : ∀ i : Fin n, i.val < p → σ i = i) :
    kendallWeight (tailPerm hpn σ hσ) = kendallWeight σ := by
  rw [kendallWeight_def, kendallWeight_def, ← tailPerm_one hpn]
  exact kendallTauDist_tailPerm hpn hσ (fun _ _ ↦ rfl)

/-- The suffix index set $[n] \setminus [p] = \{i \in \mathrm{Fin}\,n \mid p \le i\}$. -/
def tailIndexSet (n p : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ p ≤ i.val

/-- Unfolding equation for `tailIndexSet`. -/
theorem tailIndexSet_def (n p : ℕ) :
    tailIndexSet n p = Finset.univ.filter fun i : Fin n ↦ p ≤ i.val := by rfl

/-- Membership characterization for `tailIndexSet n p`. -/
@[simp, grind =]
theorem mem_tailIndexSet_iff {n p : ℕ} {i : Fin n} :
    i ∈ tailIndexSet n p ↔ p ≤ i.val := by
  simp [tailIndexSet_def]

/-- For `p + m = n`, `tailIndexSet n p` has cardinality `m`. -/
theorem card_tailIndexSet {n p m : ℕ} (hpn : p + m = n) :
    (tailIndexSet n p).card = m := by
  have hbij : (tailIndexSet n p).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ tailIndexSet n p) ↦
        (⟨i.val - p, by have := mem_tailIndexSet_iff.mp hi; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h₁ := mem_tailIndexSet_iff.mp hi₁
      have h₂ := mem_tailIndexSet_iff.mp hi₂
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨p + k.val, by omega⟩, mem_tailIndexSet_iff.mpr (by dsimp; omega), ?_⟩
      exact Fin.ext (by dsimp; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Canonical identification: for any permutation `σ : Perm (Fin n)` fixing all coordinates `< p`
(`p + m = n`), the $S$-puncturing `puncturePerm (tailIndexSet n p) σ` (`σ|_{[n] \setminus [p]}`)
coincides with `tailPerm hpn σ hfix` under `finCongr`. -/
theorem puncturePerm_tailIndexSet_eq_tailPerm {n p m : ℕ} (hpn : p + m = n)
    {σ : Perm (Fin n)} (hfix : ∀ i : Fin n, i.val < p → σ i = i) :
    puncturePerm (tailIndexSet n p) σ =
      Equiv.permCongr (finCongr (card_tailIndexSet hpn)).symm (tailPerm hpn σ hfix) := by
  set S := tailIndexSet n p
  have hScard : S.card = m := card_tailIndexSet hpn
  have heS : ∀ k : Fin S.card,
      (S.orderIsoOfFin rfl k).1 = ⟨p + (finCongr hScard k).val, by omega⟩ := by
    let g₁ : Fin S.card ≃o Fin m :=
      { toEquiv := finCongr hScard, map_rel_iff' := @fun _ _ ↦ Iff.rfl }
    let g₂ : Fin m ≃o S :=
      { toEquiv :=
          { toFun := fun k ↦ ⟨⟨p + k.val, by omega⟩, mem_tailIndexSet_iff.mpr (by dsimp; omega)⟩
            invFun := fun x ↦ ⟨x.1.val - p, by have := mem_tailIndexSet_iff.mp x.2; omega⟩
            left_inv := fun k ↦ Fin.ext (by dsimp; omega)
            right_inv := fun x ↦ Subtype.ext (Fin.ext (by
              have := mem_tailIndexSet_iff.mp x.2; dsimp; omega)) }
        map_rel_iff' := @fun a b ↦ by
          change p + a.val ≤ p + b.val ↔ a ≤ b
          rw [Fin.le_def]
          omega }
    have huniq : S.orderIsoOfFin rfl = g₁.trans g₂ := Subsingleton.elim _ _
    intro k
    have hk := congrArg (fun (e : Fin S.card ≃o S) ↦ (e k).1) huniq
    exact hk
  apply eq_of_lt_iff_lt
  intro k l
  rw [puncturePerm_lt_iff, heS k, heS l, Equiv.permCongr_apply, Equiv.permCongr_apply,
    Fin.lt_def, Fin.lt_def]
  change (σ ⟨p + (finCongr hScard k).val, by omega⟩).val <
      (σ ⟨p + (finCongr hScard l).val, by omega⟩).val ↔
    (tailPerm hpn σ hfix (finCongr hScard k)).val <
      (tailPerm hpn σ hfix (finCongr hScard l)).val
  rw [← add_val_tailPerm_apply hpn σ hfix (finCongr hScard k),
    ← add_val_tailPerm_apply hpn σ hfix (finCongr hScard l)]
  omega

end TailPerm

end Papers.arxiv_2405_14228

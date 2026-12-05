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

public import Papers.arxiv_2405_14228.AveragingBound

/-!
# Slice Uniformity and Coordinate-Completion Structure of $t$-Balanced Codes (`arXiv:2405.14228v1`)

This module formalizes boundary-slice cardinality uniformity, $t$-balanced puncturing inheritance,
and the unique coordinate-completion theorem on $X_{s, t}$ from Section 4 (`lines 327–379`) of
Benjamin Jany and Alberto Ravagnani, *$t$-Balanced Codes with the Kendall-$\tau$ Metric*
(`arXiv:2405.14228v1`).

## Main declarations

* `Papers.arxiv_2405_14228.dvd_card_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_codeSlice_zero_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_codeSlice_last_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_image_punctureErase_codeSlice_zero_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_image_punctureErase_codeSlice_last_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_punctureCode_erase_codeSlice_zero_of_isTBalancedCode`,
  `Papers.arxiv_2405_14228.card_punctureCode_erase_codeSlice_last_of_isTBalancedCode`:
  exact divisibility `(n + 1) ∣ C.card` and uniform cardinality `C.card / (n + 1)` of every first-
  and last-coordinate punctured slice of a $t$-balanced code.
* `Papers.arxiv_2405_14228.isTBalancedCode_image_punctureErase_zero`,
  `Papers.arxiv_2405_14228.isTBalancedCode_image_punctureErase_last`,
  `Papers.arxiv_2405_14228.isTBalancedCode_punctureCode_erase_zero`,
  `Papers.arxiv_2405_14228.isTBalancedCode_punctureCode_erase_last`,
  `Papers.arxiv_2405_14228.not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three`,
  `Papers.arxiv_2405_14228.not_isTBalancedCode_punctureCode_alternatingGroupCode_three`:
  repaired $t$-balanced inheritance under boundary puncturing when `t < n` on `Perm (Fin (n + 1))`,
  together with the `n = 3, t = 2` (`A_3`) counterexamples at the excluded boundary `t = n - 1`.
* `Papers.arxiv_2405_14228.optStructureIndexSet`,
  `Papers.arxiv_2405_14228.existsUnique_mem_isTBalancedCode_eq`,
  `Papers.arxiv_2405_14228.existsUnique_mem_isTBalancedCode_eq_on_optStructureIndexSet`,
  `Papers.arxiv_2405_14228.example_optstructure_alternatingGroup_four`:
  the index family $X_{s, t}$, unique codeword completion from any injective $(n - t)$-tuple on
  $X_{s, t}$, and concrete verification on $A_4$.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 4, `lines 327–379`):
  - Lemma (`\label{lem:optpunct}`, `lines 334–338`):
    `card_image_punctureErase_codeSlice_zero_of_isTBalancedCode`,
    `card_image_punctureErase_codeSlice_last_of_isTBalancedCode`,
    `card_punctureCode_erase_codeSlice_zero_of_isTBalancedCode`,
    `card_punctureCode_erase_codeSlice_last_of_isTBalancedCode`,
    `isTBalancedCode_image_punctureErase_zero`,
    `isTBalancedCode_image_punctureErase_last`,
    `isTBalancedCode_punctureCode_erase_zero`,
    `isTBalancedCode_punctureCode_erase_last`
  - Theorem (`\label{thm:optstructure}`, `lines 353–369`):
    `optStructureIndexSet`, `existsUnique_mem_isTBalancedCode_eq`,
    `existsUnique_mem_isTBalancedCode_eq_on_optStructureIndexSet`
  - Example (`lines 373–378`): `example_optstructure_alternatingGroup_four`

## Formalization Notes

* Lemma `\label{lem:optpunct}` (`lines 337–338`): the second sentence omits `t ≤ n - 2` (`t < m` on
  `Perm (Fin (m + 1))`). When `t = n - 1` (for example `n = 3, t = 2, C = A_3`), each punctured
  slice has cardinality `1 < 2` and therefore fails the `2 ≤ C.card` code requirement
  (`not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three`).
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section OptimalPuncturing

private lemma isTBalancedCode_image_permCongr_iff {m k t : ℕ} (h : m = k)
    (C : Finset (Perm (Fin m))) :
    IsTBalancedCode t (C.image (Equiv.permCongr (finCongr h))) ↔ IsTBalancedCode t C := by
  subst h
  have heq : C.image (Equiv.permCongr (finCongr rfl)) = C := by
    ext σ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have h1 : Equiv.permCongr (finCongr rfl) τ = τ := by ext x; simp
      rwa [h1]
    · intro hσ
      refine ⟨σ, hσ, ?_⟩
      ext x; simp
  rw [heq]

/-- For any $t$-balanced code `C ⊆ Perm (Fin (n + 1))`, `(n + 1)` divides `C.card` with quotient
`n! / t!`. -/
theorem dvd_card_of_isTBalancedCode {n t : ℕ} {C : Finset (Perm (Fin (n + 1)))}
    (hC : IsTBalancedCode t C) :
    n + 1 ∣ C.card ∧ C.card / (n + 1) = n.factorial / t.factorial := by
  have hlt : t < n + 1 := hC.lt_length
  have htn : t ≤ n := by omega
  have hcard := (isTBalancedCode_iff.mp hC).2.2.2.2
  have hmul : C.card = (n + 1) * (n.factorial / t.factorial) := by
    rw [hcard, Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial htn)]
  refine ⟨⟨n.factorial / t.factorial, hmul⟩, ?_⟩
  rw [hmul, Nat.mul_div_right _ (Nat.succ_pos n)]

private lemma card_codeSlice_eq_of_isTBalancedCode {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C)
    (i : Fin (n + 1))
    (hcard_img : ∀ k : Fin (n + 1),
      ((codeSlice C i k).image (punctureErase i)).card = (codeSlice C i k).card)
    (hdist_img : ∀ σ τ : Perm (Fin (n + 1)), σ i = τ i →
      kendallTauDist (punctureErase i σ) (punctureErase i τ) = kendallTauDist σ τ)
    (j : Fin (n + 1)) :
    (codeSlice C i j).card = C.card / (n + 1) := by
  have hlt : t < n + 1 := hC.lt_length
  have htn : t ≤ n := by omega
  rcases isTBalancedCode_iff.mp hC with ⟨-, -, -, hdist, hcard⟩
  have hbound : ∀ k : Fin (n + 1), (codeSlice C i k).card ≤ n.factorial / t.factorial := by
    intro k
    rw [← hcard_img k]
    refine card_le_factorial_div_of_forall_dist_gt htn fun σ' hσ' τ' hτ' hne' ↦ ?_
    rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
    have hi : σ i = τ i := (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
    rw [hdist_img σ τ hi]
    have hσC : σ ∈ C := (mem_codeSlice_iff.mp hσ).1
    have hτC : τ ∈ C := (mem_codeSlice_iff.mp hτ).1
    exact lt_of_lt_of_le hdist (codeMinKendallDist_le_of_ne hσC hτC fun h ↦ hne' (congrArg _ h))
  have hsum : (∑ k : Fin (n + 1), (codeSlice C i k).card) =
      ∑ _k : Fin (n + 1), (n.factorial / t.factorial) := by
    rw [sum_card_codeSlice, hcard, Nat.factorial_succ,
      Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial htn), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hall := Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hbound k) |>.mp hsum
  have hslice := hall j (Finset.mem_univ j)
  exact hslice.trans (dvd_card_of_isTBalancedCode hC).2.symm

/-- Every `0`-slice of a $t$-balanced code `C ⊆ Perm (Fin (n + 1))` has cardinality
`C.card / (n + 1)`. -/
theorem card_codeSlice_zero_of_isTBalancedCode {n t : ℕ} {C : Finset (Perm (Fin (n + 1)))}
    (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    (codeSlice C 0 j).card = C.card / (n + 1) :=
  card_codeSlice_eq_of_isTBalancedCode hC 0
    (card_image_punctureErase_codeSlice_zero C)
    (fun _ _ h ↦ kendallTauDist_punctureErase_zero h) j

/-- Every `(Fin.last n)`-slice of a $t$-balanced code `C ⊆ Perm (Fin (n + 1))` has cardinality
`C.card / (n + 1)`. -/
theorem card_codeSlice_last_of_isTBalancedCode {n t : ℕ} {C : Finset (Perm (Fin (n + 1)))}
    (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    (codeSlice C (Fin.last n) j).card = C.card / (n + 1) :=
  card_codeSlice_eq_of_isTBalancedCode hC (Fin.last n)
    (card_image_punctureErase_codeSlice_last C)
    (fun _ _ h ↦ kendallTauDist_punctureErase_last h) j

/-- Puncturing the `0`-slice `codeSlice C 0 j` of a $t$-balanced code at coordinate `0` yields a
set of cardinality `C.card / (n + 1)`. -/
theorem card_image_punctureErase_codeSlice_zero_of_isTBalancedCode {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    ((codeSlice C 0 j).image (punctureErase 0)).card = C.card / (n + 1) := by
  rw [card_image_punctureErase_codeSlice_zero]
  exact card_codeSlice_zero_of_isTBalancedCode hC j

/-- Puncturing the last-coordinate slice `codeSlice C (Fin.last n) j` of a $t$-balanced code at
`Fin.last n` yields a set of cardinality `C.card / (n + 1)`. -/
theorem card_image_punctureErase_codeSlice_last_of_isTBalancedCode {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    ((codeSlice C (Fin.last n) j).image (punctureErase (Fin.last n))).card =
      C.card / (n + 1) := by
  rw [card_image_punctureErase_codeSlice_last]
  exact card_codeSlice_last_of_isTBalancedCode hC j

/-- `punctureCode (Finset.univ.erase 0) (codeSlice C 0 j)` has cardinality `C.card / (n + 1)` for
every $t$-balanced code `C ⊆ Perm (Fin (n + 1))`. -/
theorem card_punctureCode_erase_codeSlice_zero_of_isTBalancedCode {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    (punctureCode (Finset.univ.erase (0 : Fin (n + 1))) (codeSlice C 0 j)).card =
      C.card / (n + 1) := by
  rw [card_punctureCode_erase_eq]
  exact card_image_punctureErase_codeSlice_zero_of_isTBalancedCode hC j

/-- `punctureCode (Finset.univ.erase (Fin.last n)) (codeSlice C (Fin.last n) j)` has cardinality
`C.card / (n + 1)` for every $t$-balanced code `C ⊆ Perm (Fin (n + 1))`. -/
theorem card_punctureCode_erase_codeSlice_last_of_isTBalancedCode {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (j : Fin (n + 1)) :
    (punctureCode (Finset.univ.erase (Fin.last n)) (codeSlice C (Fin.last n) j)).card =
      C.card / (n + 1) := by
  rw [card_punctureCode_erase_eq]
  exact card_image_punctureErase_codeSlice_last_of_isTBalancedCode hC j

private lemma isTBalancedCode_image_punctureErase_aux {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (ht : t < n)
    (i : Fin (n + 1))
    (hcard_img : ∀ k : Fin (n + 1),
      ((codeSlice C i k).image (punctureErase i)).card = (codeSlice C i k).card)
    (hdist_img : ∀ σ τ : Perm (Fin (n + 1)), σ i = τ i →
      kendallTauDist (punctureErase i σ) (punctureErase i τ) = kendallTauDist σ τ)
    (j : Fin (n + 1)) :
    IsTBalancedCode t ((codeSlice C i j).image (punctureErase i)) := by
  have htn : t ≤ n := ht.le
  have hcard_slice := card_codeSlice_eq_of_isTBalancedCode hC i hcard_img hdist_img j
  rcases isTBalancedCode_iff.mp hC with ⟨-, ht₁, -, hdist, -⟩
  have hcard_D : ((codeSlice C i j).image (punctureErase i)).card =
      n.factorial / t.factorial := by
    rw [hcard_img j, hcard_slice, (dvd_card_of_isTBalancedCode hC).2]
  have ht1_le : t + 1 ≤ n.factorial / t.factorial := by
    rw [Nat.le_div_iff_mul_le (Nat.factorial_pos t), ← Nat.factorial_succ]
    exact Nat.factorial_le ht
  have h2 : 2 ≤ ((codeSlice C i j).image (punctureErase i)).card := by omega
  refine isTBalancedCode_iff.mpr ⟨h2, ht₁, htn, ?_, hcard_D⟩
  rw [Nat.lt_iff_add_one_le, le_codeMinKendallDist_iff h2]
  intro σ' hσ' τ' hτ' hne'
  rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
  rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
  have hi : σ i = τ i := (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
  rw [hdist_img σ τ hi]
  have hle := codeMinKendallDist_le_of_ne (mem_codeSlice_iff.mp hσ).1
    (mem_codeSlice_iff.mp hτ).1 (fun h ↦ hne' (congrArg _ h))
  omega

/-- If `C ⊆ Perm (Fin (n + 1))` is $t$-balanced and `t < n` (the sharp condition excluding `t = n`),
puncturing `codeSlice C 0 j` at `0` yields a $t$-balanced code in `Perm (Fin n)`. -/
theorem isTBalancedCode_image_punctureErase_zero {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (ht : t < n)
    (j : Fin (n + 1)) :
    IsTBalancedCode t ((codeSlice C 0 j).image (punctureErase 0)) :=
  isTBalancedCode_image_punctureErase_aux hC ht 0
    (card_image_punctureErase_codeSlice_zero C)
    (fun _ _ h ↦ kendallTauDist_punctureErase_zero h) j

/-- If `C ⊆ Perm (Fin (n + 1))` is $t$-balanced and `t < n`, puncturing `codeSlice C (Fin.last n) j`
at `Fin.last n` yields a $t$-balanced code in `Perm (Fin n)`. -/
theorem isTBalancedCode_image_punctureErase_last {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (ht : t < n)
    (j : Fin (n + 1)) :
    IsTBalancedCode t ((codeSlice C (Fin.last n) j).image (punctureErase (Fin.last n))) :=
  isTBalancedCode_image_punctureErase_aux hC ht (Fin.last n)
    (card_image_punctureErase_codeSlice_last C)
    (fun _ _ h ↦ kendallTauDist_punctureErase_last h) j

/-- If `C ⊆ Perm (Fin (n + 1))` is $t$-balanced and `t < n`,
`punctureCode (Finset.univ.erase 0) (codeSlice C 0 j)` is $t$-balanced. -/
theorem isTBalancedCode_punctureCode_erase_zero {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (ht : t < n)
    (j : Fin (n + 1)) :
    IsTBalancedCode t (punctureCode (Finset.univ.erase (0 : Fin (n + 1))) (codeSlice C 0 j)) := by
  rw [punctureCode_erase_eq_image_permCongr, isTBalancedCode_image_permCongr_iff]
  exact isTBalancedCode_image_punctureErase_zero hC ht j

/-- If `C ⊆ Perm (Fin (n + 1))` is $t$-balanced and `t < n`,
`punctureCode (Finset.univ.erase (Fin.last n)) (codeSlice C (Fin.last n) j)` is $t$-balanced. -/
theorem isTBalancedCode_punctureCode_erase_last {n t : ℕ}
    {C : Finset (Perm (Fin (n + 1)))} (hC : IsTBalancedCode t C) (ht : t < n)
    (j : Fin (n + 1)) :
    IsTBalancedCode t
      (punctureCode (Finset.univ.erase (Fin.last n)) (codeSlice C (Fin.last n) j)) := by
  rw [punctureCode_erase_eq_image_permCongr, isTBalancedCode_image_permCongr_iff]
  exact isTBalancedCode_image_punctureErase_last hC ht j

/-- Boundary counterexample at `n = 3, t = 2 = n - 1`: `alternatingGroupCode 3` is $2$-balanced,
yet puncturing its `(0, 0)`-slice yields a singleton of cardinality `1 < 2`, which fails
`IsTBalancedCode 2`. -/
theorem not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three :
    IsTBalancedCode 2 (alternatingGroupCode 3) ∧
      ((codeSlice (alternatingGroupCode 3) 0 0).image (punctureErase 0)).card = 1 ∧
      ¬ IsTBalancedCode 2 ((codeSlice (alternatingGroupCode 3) 0 0).image (punctureErase 0)) := by
  have hC : IsTBalancedCode 2 (alternatingGroupCode 3) :=
    isTBalancedCode_two_alternatingGroupCode (by decide)
  have hcard : ((codeSlice (alternatingGroupCode 3) 0 0).image (punctureErase 0)).card = 1 := by
    rw [card_image_punctureErase_codeSlice_zero_of_isTBalancedCode hC 0,
      (isTBalancedCode_iff.mp hC).2.2.2.2]
    decide
  refine ⟨hC, hcard, fun hc ↦ ?_⟩
  have h2 := (isTBalancedCode_iff.mp hc).1
  omega

/-- `punctureCode` formulation of the `n = 3, t = 2` boundary counterexample:
`punctureCode (Finset.univ.erase 0) (codeSlice (alternatingGroupCode 3) 0 0)` has cardinality `1`
and is not $2$-balanced. -/
theorem not_isTBalancedCode_punctureCode_alternatingGroupCode_three :
    (punctureCode (Finset.univ.erase (0 : Fin 3))
      (codeSlice (alternatingGroupCode 3) 0 0)).card = 1 ∧
      ¬ IsTBalancedCode 2
        (punctureCode (Finset.univ.erase (0 : Fin 3))
          (codeSlice (alternatingGroupCode 3) 0 0)) := by
  have hbase := not_isTBalancedCode_image_punctureErase_alternatingGroupCode_three
  refine ⟨?_, ?_⟩
  · rw [card_punctureCode_erase_eq]
    exact hbase.2.1
  · rw [punctureCode_erase_eq_image_permCongr, isTBalancedCode_image_permCongr_iff]
    exact hbase.2.2

end OptimalPuncturing

section OptStructure

/-- The boundary-complement index family $X_{s, t} = \{j \in \mathrm{Fin}\,n \mid j < s \lor
t + s \le j\}$ consisting of the first `s` coordinates and the last `n - t - s` coordinates. -/
def optStructureIndexSet (n s t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val < s ∨ t + s ≤ j.val

/-- Unfolding equation for `optStructureIndexSet`. -/
theorem optStructureIndexSet_def (n s t : ℕ) :
    optStructureIndexSet n s t =
      Finset.univ.filter fun j : Fin n ↦ j.val < s ∨ t + s ≤ j.val := by rfl

/-- Membership characterization for `optStructureIndexSet n s t`. -/
@[simp, grind =]
theorem mem_optStructureIndexSet_iff {n s t : ℕ} {j : Fin n} :
    j ∈ optStructureIndexSet n s t ↔ j.val < s ∨ t + s ≤ j.val := by
  simp [optStructureIndexSet_def]

/-- At `s = 0`, `optStructureIndexSet n 0 t` equals `{j : Fin n | t ≤ j.val}` ($X_{0, t}$). -/
theorem optStructureIndexSet_zero (n t : ℕ) :
    optStructureIndexSet n 0 t = Finset.univ.filter fun j : Fin n ↦ t ≤ j.val := by
  ext j
  simp

/-- At `s = n - t` (`t ≤ n`), `optStructureIndexSet n (n - t) t` equals
`{j : Fin n | j.val < n - t}` ($X_{n - t, t}$). -/
theorem optStructureIndexSet_sub {n t : ℕ} (ht : t ≤ n) :
    optStructureIndexSet n (n - t) t = Finset.univ.filter fun j : Fin n ↦ j.val < n - t := by
  ext j
  simp only [mem_optStructureIndexSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hj := j.isLt
  omega

/-- For `t ≤ n` and `s ≤ n - t`, `optStructureIndexSet n s t` has cardinality `n - t`. -/
theorem card_optStructureIndexSet {n s t : ℕ} (ht : t ≤ n) (hs : s ≤ n - t) :
    (optStructureIndexSet n s t).card = n - t := by
  have hbij : (optStructureIndexSet n s t).card = (Finset.univ : Finset (Fin (n - t))).card := by
    refine Finset.card_bij
      (fun (j : Fin n) (hj : j ∈ optStructureIndexSet n s t) ↦
        if hlt : j.val < s then (⟨j.val, by omega⟩ : Fin (n - t))
        else ⟨j.val - t, by have := mem_optStructureIndexSet_iff.mp hj; omega⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ := mem_optStructureIndexSet_iff.mp hj₁
      have h₂ := mem_optStructureIndexSet_iff.mp hj₂
      have hv := congrArg Fin.val heq
      by_cases ha : j₁.val < s <;> by_cases hb : j₂.val < s <;>
        simp only [ha, hb, ↓reduceDIte] at hv
      · exact Fin.ext hv
      · omega
      · omega
      · exact Fin.ext (by omega)
    · intro k _
      by_cases hk : k.val < s
      · refine ⟨⟨k.val, by omega⟩, mem_optStructureIndexSet_iff.mpr (Or.inl hk), ?_⟩
        simp [hk]
      · refine ⟨⟨k.val + t, by omega⟩, mem_optStructureIndexSet_iff.mpr (Or.inr (by dsimp; omega)),
          ?_⟩
        have hnot : ¬ k.val + t < s := by omega
        simp only [hnot, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- For any $t$-balanced code `C ⊆ Perm (Fin n)`, any `s ≤ n - t`, and any injective sequence
`v : Fin (n - t) ↪ Fin n`, there exists a unique codeword `σ ∈ C` taking value `v j` for `j < s`
and `v (j - t)` for `t + s ≤ j`. -/
theorem existsUnique_mem_isTBalancedCode_eq {n t s : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) (hs : s ≤ n - t) (v : Fin (n - t) ↪ Fin n) :
    ∃! σ : Perm (Fin n), σ ∈ C ∧
      (∀ (j : Fin n) (hj : j.val < s), σ j = v ⟨j.val, by omega⟩) ∧
      (∀ (j : Fin n) (hj : t + s ≤ j.val), σ j = v ⟨j.val - t, by omega⟩) := by
  have hsub : ∀ r : ℕ, 1 ≤ r → ∀ (m : ℕ) (D : Finset (Perm (Fin m))),
      IsTBalancedCode t D → ∀ (hmr : m - t = r) (s' : ℕ) (hs' : s' ≤ r),
      ∀ w : Fin (m - t) ↪ Fin m,
        ∃! σ : Perm (Fin m), σ ∈ D ∧
          (∀ (j : Fin m) (hj : j.val < s'), σ j = w ⟨j.val, by omega⟩) ∧
          (∀ (j : Fin m) (hj : t + s' ≤ j.val), σ j = w ⟨j.val - t, by omega⟩) := by
    intro r
    induction r with
    | zero =>
      intro hr
      omega
    | succ r' ih =>
      intro _ m D hD hmr s' hs' w
      have htm_lt : t < m := hD.lt_length
      have ht₁ : 1 ≤ t := (isTBalancedCode_iff.mp hD).2.1
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      cases r' with
      | zero =>
        have htp : t = p := by omega
        by_cases hs0 : s' = 0
        · subst hs0
          have hcard1 : (codeSlice D (Fin.last p) (w ⟨0, by omega⟩)).card = 1 := by
            rw [card_codeSlice_last_of_isTBalancedCode hD, (isTBalancedCode_iff.mp hD).2.2.2.2,
              htp, Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos p),
              Nat.div_self (Nat.succ_pos p)]
          obtain ⟨σ₀, hσ₀⟩ := Finset.card_eq_one.mp hcard1
          refine ⟨σ₀, ⟨?_, fun j hj ↦ absurd hj (by omega), fun j hj ↦ ?_⟩, ?_⟩
          · have hmem : σ₀ ∈ codeSlice D (Fin.last p) (w ⟨0, by omega⟩) :=
              hσ₀ ▸ Finset.mem_singleton_self _
            exact (mem_codeSlice_iff.mp hmem).1
          · have hmem : σ₀ ∈ codeSlice D (Fin.last p) (w ⟨0, by omega⟩) :=
              hσ₀ ▸ Finset.mem_singleton_self _
            have hj_eq : j = Fin.last p := Fin.ext (by dsimp; omega)
            exact (congrArg σ₀ hj_eq).trans
              ((mem_codeSlice_iff.mp hmem).2.trans
                (congrArg w (Fin.ext (by dsimp; omega))))
          · rintro σ ⟨hσD, -, h2⟩
            have hjlast : σ (Fin.last p) = w ⟨0, by omega⟩ := by
              have hval := h2 (Fin.last p) (by dsimp; omega)
              have hi_eq : (⟨(Fin.last p).val - t, by omega⟩ : Fin (p + 1 - t)) =
                  ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hi_eq] at hval
            have hmem : σ ∈ ({σ₀} : Finset (Perm (Fin (p + 1)))) :=
              hσ₀ ▸ mem_codeSlice_iff.mpr ⟨hσD, hjlast⟩
            exact Finset.mem_singleton.mp hmem
        · have hs1 : s' = 1 := by omega
          subst hs1
          have hcard1 : (codeSlice D 0 (w ⟨0, by omega⟩)).card = 1 := by
            rw [card_codeSlice_zero_of_isTBalancedCode hD, (isTBalancedCode_iff.mp hD).2.2.2.2,
              htp, Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos p),
              Nat.div_self (Nat.succ_pos p)]
          obtain ⟨σ₀, hσ₀⟩ := Finset.card_eq_one.mp hcard1
          refine ⟨σ₀, ⟨?_, fun j hj ↦ ?_, fun j hj ↦ absurd hj (by omega)⟩, ?_⟩
          · have hmem : σ₀ ∈ codeSlice D 0 (w ⟨0, by omega⟩) :=
              hσ₀ ▸ Finset.mem_singleton_self _
            exact (mem_codeSlice_iff.mp hmem).1
          · have hmem : σ₀ ∈ codeSlice D 0 (w ⟨0, by omega⟩) :=
              hσ₀ ▸ Finset.mem_singleton_self _
            have hj_eq : j = 0 := Fin.ext (by dsimp; omega)
            exact (congrArg σ₀ hj_eq).trans
              ((mem_codeSlice_iff.mp hmem).2.trans
                (congrArg w (Fin.ext (by dsimp; omega))))
          · rintro σ ⟨hσD, h1, -⟩
            have hj0 : σ 0 = w ⟨0, by omega⟩ := by
              have hval := h1 0 (by simp)
              exact hval.trans (congrArg w (Fin.ext (by simp)))
            have hmem : σ ∈ ({σ₀} : Finset (Perm (Fin (p + 1)))) :=
              hσ₀ ▸ mem_codeSlice_iff.mpr ⟨hσD, hj0⟩
            exact Finset.mem_singleton.mp hmem
      | succ k =>
        have htp : t < p := by omega
        have hpr : p - t = k + 1 := by omega
        by_cases hspos : 1 ≤ s'
        · set a : Fin (p + 1) := w ⟨0, by omega⟩
          set D' : Finset (Perm (Fin p)) := (codeSlice D 0 a).image (punctureErase 0)
          have hD' : IsTBalancedCode t D' := isTBalancedCode_image_punctureErase_zero hD htp a
          let w' : Fin (p - t) ↪ Fin p :=
            { toFun := fun u ↦
                psiMap a (w ⟨u.val + 1, by omega⟩)
                  (w.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
              inj' := fun u₁ u₂ hu ↦ by
                rw [psiMap_eq_psiMap_iff] at hu
                have hinj := congrArg Fin.val (w.injective hu)
                exact Fin.ext (by dsimp at hinj; omega) }
          obtain ⟨τ, ⟨hτD', hτ1, hτ2⟩, hτuniq⟩ :=
            ih (by omega) p D' hD' hpr (s' - 1) (by omega) w'
          rcases Finset.mem_image.mp hτD' with ⟨σ₀, hσ₀slice, hσ₀punc⟩
          rcases mem_codeSlice_iff.mp hσ₀slice with ⟨hσ₀D, hσ₀0⟩
          have hw'_succ : ∀ u : Fin (p - t),
              a.succAbove (w' u) = w ⟨u.val + 1, by omega⟩ :=
            fun u ↦ succAbove_psiMap a (w ⟨u.val + 1, by omega⟩)
              (w.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
          have hlift : ∀ σ ∈ D, σ 0 = a →
              (((∀ (j : Fin (p + 1)) (hj : j.val < s'), σ j = w ⟨j.val, by omega⟩) ∧
                (∀ (j : Fin (p + 1)) (hj : t + s' ≤ j.val),
                  σ j = w ⟨j.val - t, by omega⟩)) ↔
               ((∀ (j : Fin p) (hj : j.val < s' - 1),
                  punctureErase 0 σ j = w' ⟨j.val, by omega⟩) ∧
                (∀ (j : Fin p) (hj : t + (s' - 1) ≤ j.val),
                  punctureErase 0 σ j = w' ⟨j.val - t, by omega⟩))) := by
            intro σ _ hσ0
            have hpunc_succ : ∀ j : Fin p,
                a.succAbove (punctureErase 0 σ j) = σ j.succ := fun j ↦ by
              rw [← hσ0, punctureErase_apply, succAbove_psiMap, Fin.succAbove_zero]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
              · apply Fin.succAbove_right_injective (p := a)
                rw [hpunc_succ, hw'_succ]
                exact (h1 j.succ (by simp; omega)).trans (congrArg w (Fin.ext (by simp)))
              · apply Fin.succAbove_right_injective (p := a)
                rw [hpunc_succ, hw'_succ]
                exact (h2 j.succ (by simp; omega)).trans (congrArg w (Fin.ext (by simp; omega)))
            · rintro ⟨h1', h2'⟩
              refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
              · by_cases hj0 : j.val = 0
                · have hj_eq : j = 0 := Fin.ext hj0
                  exact (congrArg σ hj_eq).trans
                    (hσ0.trans (congrArg w (Fin.ext (by dsimp; exact hj0.symm))))
                · obtain ⟨u, hu⟩ : ∃ u : Fin p, j = u.succ :=
                    ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
                  subst hu
                  have hu_lt : u.val < s' - 1 := by simp at hj; omega
                  have hpu := congrArg a.succAbove (h1' u hu_lt)
                  rw [hpunc_succ, hw'_succ] at hpu
                  exact hpu.trans (congrArg w (Fin.ext (by simp)))
              · obtain ⟨u, hu⟩ : ∃ u : Fin p, j = u.succ :=
                    ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp at hj ⊢; omega)⟩
                subst hu
                have hu_ge : t + (s' - 1) ≤ u.val := by simp at hj; omega
                have hpu := congrArg a.succAbove (h2' u hu_ge)
                rw [hpunc_succ, hw'_succ] at hpu
                exact hpu.trans (congrArg w (Fin.ext (by simp; omega)))
          refine ⟨σ₀, ⟨hσ₀D, (hlift σ₀ hσ₀D hσ₀0).mpr ⟨by rwa [hσ₀punc], by rwa [hσ₀punc]⟩⟩, ?_⟩
          rintro σ ⟨hσD, h1, h2⟩
          have hσ0 : σ 0 = a := by
            have hv := h1 0 (by simp; omega)
            exact hv.trans (congrArg w (Fin.ext (by simp)))
          have hpunc_mem : punctureErase 0 σ ∈ D' :=
            Finset.mem_image.mpr ⟨σ, mem_codeSlice_iff.mpr ⟨hσD, hσ0⟩, rfl⟩
          have hpunc_spec := (hlift σ hσD hσ0).mp ⟨h1, h2⟩
          have hpunc_eq : punctureErase 0 σ = τ :=
            hτuniq (punctureErase 0 σ) ⟨hpunc_mem, hpunc_spec.1, hpunc_spec.2⟩
          exact punctureErase_injective_of_apply_eq (hσ0.trans hσ₀0.symm)
            (hpunc_eq.trans hσ₀punc.symm)
        · have hs0 : s' = 0 := by omega
          subst hs0
          set b : Fin (p + 1) := w ⟨p - t, by omega⟩
          set D' : Finset (Perm (Fin p)) :=
            (codeSlice D (Fin.last p) b).image (punctureErase (Fin.last p))
          have hD' : IsTBalancedCode t D' := isTBalancedCode_image_punctureErase_last hD htp b
          let w' : Fin (p - t) ↪ Fin p :=
            { toFun := fun u ↦
                psiMap b (w ⟨u.val, by omega⟩)
                  (w.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
              inj' := fun u₁ u₂ hu ↦ by
                rw [psiMap_eq_psiMap_iff] at hu
                have hinj := congrArg Fin.val (w.injective hu)
                exact Fin.ext (by dsimp at hinj; omega) }
          obtain ⟨τ, ⟨hτD', -, hτ2⟩, hτuniq⟩ :=
            ih (by omega) p D' hD' hpr 0 (by omega) w'
          rcases Finset.mem_image.mp hτD' with ⟨σ₀, hσ₀slice, hσ₀punc⟩
          rcases mem_codeSlice_iff.mp hσ₀slice with ⟨hσ₀D, hσ₀last⟩
          have hw'_cast : ∀ u : Fin (p - t),
              b.succAbove (w' u) = w ⟨u.val, by omega⟩ :=
            fun u ↦ succAbove_psiMap b (w ⟨u.val, by omega⟩)
              (w.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
          have hlift : ∀ σ ∈ D, σ (Fin.last p) = b →
              ((∀ (j : Fin (p + 1)) (hj : t + 0 ≤ j.val), σ j = w ⟨j.val - t, by omega⟩) ↔
               (∀ (j : Fin p) (hj : t + 0 ≤ j.val),
                 punctureErase (Fin.last p) σ j = w' ⟨j.val - t, by omega⟩)) := by
            intro σ _ hσlast
            have hpunc_cast : ∀ j : Fin p,
                b.succAbove (punctureErase (Fin.last p) σ j) = σ j.castSucc := fun j ↦ by
              rw [← hσlast, punctureErase_apply, succAbove_psiMap, Fin.succAbove_last]
            constructor
            · intro h2 j hj
              apply Fin.succAbove_right_injective (p := b)
              rw [hpunc_cast, hw'_cast]
              exact (h2 j.castSucc (by simpa using hj)).trans (congrArg w (Fin.ext (by simp)))
            · intro h2' j hj
              by_cases hjlast : j.val = p
              · have hj_eq : j = Fin.last p := Fin.ext hjlast
                exact (congrArg σ hj_eq).trans
                  (hσlast.trans (congrArg w (Fin.ext (by dsimp; rw [hjlast]))))
              · obtain ⟨u, hu⟩ : ∃ u : Fin p, j = u.castSucc :=
                  ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
                subst hu
                have hu_ge : t + 0 ≤ u.val := by simpa using hj
                have hpu := congrArg b.succAbove (h2' u hu_ge)
                rw [hpunc_cast, hw'_cast] at hpu
                exact hpu.trans (congrArg w (Fin.ext (by simp)))
          refine ⟨σ₀, ⟨hσ₀D, fun j hj ↦ absurd hj (by omega),
            (hlift σ₀ hσ₀D hσ₀last).mpr (by rwa [hσ₀punc])⟩, ?_⟩
          rintro σ ⟨hσD, -, h2⟩
          have hσlast : σ (Fin.last p) = b := by
            have hv := h2 (Fin.last p) (by dsimp; omega)
            have hidx : (⟨(Fin.last p).val - t, by omega⟩ : Fin (p + 1 - t)) =
                ⟨p - t, by omega⟩ := Fin.ext rfl
            rwa [hidx] at hv
          have hpunc_mem : punctureErase (Fin.last p) σ ∈ D' :=
            Finset.mem_image.mpr ⟨σ, mem_codeSlice_iff.mpr ⟨hσD, hσlast⟩, rfl⟩
          have hpunc_spec := (hlift σ hσD hσlast).mp h2
          have hpunc_eq : punctureErase (Fin.last p) σ = τ :=
            hτuniq (punctureErase (Fin.last p) σ)
              ⟨hpunc_mem, fun j hj ↦ absurd hj (by omega), hpunc_spec⟩
          exact punctureErase_injective_of_apply_eq (hσlast.trans hσ₀last.symm)
            (hpunc_eq.trans hσ₀punc.symm)
  have hlt := hC.lt_length
  exact hsub (n - t) (by omega) n C hC rfl s hs v

/-- Piecewise formulation of unique codeword completion directly over
`j ∈ optStructureIndexSet n s t`: for any $t$-balanced code `C ⊆ Perm (Fin n)`, `s ≤ n - t`, and
`v : Fin (n - t) ↪ Fin n`, there is a unique `σ ∈ C` with `σ j = v j` when `j < s` and
`σ j = v (j - t)` when `j ≥ s` (`j ∈ optStructureIndexSet n s t`). -/
theorem existsUnique_mem_isTBalancedCode_eq_on_optStructureIndexSet {n t s : ℕ}
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode t C) (hs : s ≤ n - t)
    (v : Fin (n - t) ↪ Fin n) :
    ∃! σ : Perm (Fin n), σ ∈ C ∧
      ∀ (j : Fin n) (hj : j ∈ optStructureIndexSet n s t),
        σ j =
          if hlt : j.val < s then v ⟨j.val, by omega⟩
          else v ⟨j.val - t, by have := mem_optStructureIndexSet_iff.mp hj; omega⟩ := by
  have hlt_len := hC.lt_length
  have ht_pos : 1 ≤ t := (isTBalancedCode_iff.mp hC).2.1
  have hequiv : ∀ σ : Perm (Fin n),
      ((∀ (j : Fin n) (hj : j.val < s), σ j = v ⟨j.val, by omega⟩) ∧
        (∀ (j : Fin n) (hj : t + s ≤ j.val), σ j = v ⟨j.val - t, by omega⟩)) ↔
      (∀ (j : Fin n) (hj : j ∈ optStructureIndexSet n s t),
        σ j =
          if hlt : j.val < s then v ⟨j.val, by omega⟩
          else v ⟨j.val - t, by have := mem_optStructureIndexSet_iff.mp hj; omega⟩) := by
    intro σ
    constructor
    · rintro ⟨h1, h2⟩ j hj
      split_ifs with hlt
      · exact h1 j hlt
      · rcases mem_optStructureIndexSet_iff.mp hj with hlt' | hge
        · exact (hlt hlt').elim
        · exact h2 j hge
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hmem : j ∈ optStructureIndexSet n s t := mem_optStructureIndexSet_iff.mpr (Or.inl hj)
        have hval := h j hmem
        simpa only [hj, ↓reduceDIte] using hval
      · have hmem : j ∈ optStructureIndexSet n s t := mem_optStructureIndexSet_iff.mpr (Or.inr hj)
        have hnot : ¬ j.val < s := by omega
        have hval := h j hmem
        simpa only [hnot, ↓reduceDIte] using hval
  obtain ⟨σ₀, ⟨hσ₀C, hσ₀spec⟩, huniq⟩ := existsUnique_mem_isTBalancedCode_eq hC hs v
  refine ⟨σ₀, ⟨hσ₀C, (hequiv σ₀).mp hσ₀spec⟩, fun σ ⟨hσC, hσspec⟩ ↦ ?_⟩
  exact huniq σ ⟨hσC, (hequiv σ).mpr hσspec⟩

/-- Concrete verification of unique coordinate completion on `alternatingGroupCode 4`:
`alternatingGroupCode 4` is $2$-balanced, `[2, 1, 3, 0]` (`[3, 2, 4, 1]` in $1$-based notation) is
the unique codeword matching `(σ 0, σ 3) = (2, 0)` on `optStructureIndexSet 4 1 2 = {0, 3}`, and
any two distinct codewords in `A_4` differ on `(0, 3)`, `(0, 1)`, and `(2, 3)`. -/
theorem example_optstructure_alternatingGroup_four :
    let σ₀ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 0 2
    IsTBalancedCode 2 (alternatingGroupCode 4) ∧
      optStructureIndexSet 4 1 2 = {0, 3} ∧
      (∀ σ ∈ alternatingGroupCode 4, σ 0 = 2 ∧ σ 3 = 0 ↔ σ = σ₀) ∧
      (∀ σ ∈ alternatingGroupCode 4, ∀ τ ∈ alternatingGroupCode 4, σ ≠ τ →
        (σ 0, σ 3) ≠ (τ 0, τ 3) ∧
        (σ 0, σ 1) ≠ (τ 0, τ 1) ∧
        (σ 2, σ 3) ≠ (τ 2, τ 3)) := by
  have hC : IsTBalancedCode 2 (alternatingGroupCode 4) :=
    isTBalancedCode_two_alternatingGroupCode (by decide)
  have hX : optStructureIndexSet 4 1 2 = {0, 3} := by
    ext j
    fin_cases j <;> simp [mem_optStructureIndexSet_iff]
  refine ⟨hC, hX, ?_, ?_⟩
  · intro σ hσ
    let v : Fin 2 ↪ Fin 4 :=
      ⟨fun j ↦ if j = 0 then 2 else 0, fun j₁ j₂ h ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exfalso; revert h; decide
        · exfalso; revert h; decide
        · rfl⟩
    obtain ⟨ρ, -, huniq⟩ :=
      existsUnique_mem_isTBalancedCode_eq hC (s := 1) (by decide) v
    let σ₀ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 0 2
    have hσ₀_mem : σ₀ ∈ alternatingGroupCode 4 := by
      dsimp only [σ₀]
      rw [mem_alternatingGroupCode_iff, mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      norm_num
    have hσ₀_0 : σ₀ 0 = 2 := by decide
    have hσ₀_3 : σ₀ 3 = 0 := by decide
    have hσ₀_eq : σ₀ = ρ := by
      refine huniq _ ⟨hσ₀_mem, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        exact hσ₀_0
      · intro j hj
        have hj3 : j = 3 := Fin.ext (by omega)
        subst hj3
        exact hσ₀_3
    constructor
    · rintro ⟨h0, h3⟩
      have hσ_eq : σ = ρ := by
        refine huniq σ ⟨hσ, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hj0
          exact h0
        · intro j hj
          have hj3 : j = 3 := Fin.ext (by omega)
          subst hj3
          exact h3
      exact hσ_eq.trans hσ₀_eq.symm
    · rintro rfl
      exact ⟨hσ₀_0, hσ₀_3⟩
  · intro σ hσ τ hτ hne
    refine ⟨?_, ?_, ?_⟩
    · intro hpair
      have h0 : σ 0 = τ 0 := (Prod.ext_iff.mp hpair).1
      have h3 : σ 3 = τ 3 := (Prod.ext_iff.mp hpair).2
      have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
      let v : Fin 2 ↪ Fin 4 :=
        ⟨fun j ↦ if j = 0 then σ 0 else σ 3, fun j₁ j₂ h ↦ by
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exact (h03 h).elim
          · exact (h03 h.symm).elim
          · rfl⟩
      obtain ⟨ρ, -, huniq⟩ := existsUnique_mem_isTBalancedCode_eq hC (s := 1) (by decide) v
      have hσeq : σ = ρ := huniq σ ⟨hσ,
        fun j hj ↦ by have hj0 : j = 0 := Fin.ext (by omega); subst hj0; rfl,
        fun j hj ↦ by have hj3 : j = 3 := Fin.ext (by omega); subst hj3; rfl⟩
      have hτeq : τ = ρ := huniq τ ⟨hτ,
        fun j hj ↦ by have hj0 : j = 0 := Fin.ext (by omega); subst hj0; exact h0.symm,
        fun j hj ↦ by have hj3 : j = 3 := Fin.ext (by omega); subst hj3; exact h3.symm⟩
      exact hne (hσeq.trans hτeq.symm)
    · intro hpair
      have h0 : σ 0 = τ 0 := (Prod.ext_iff.mp hpair).1
      have h1 : σ 1 = τ 1 := (Prod.ext_iff.mp hpair).2
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      let v : Fin 2 ↪ Fin 4 :=
        ⟨fun j ↦ if j = 0 then σ 0 else σ 1, fun j₁ j₂ h ↦ by
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exact (h01 h).elim
          · exact (h01 h.symm).elim
          · rfl⟩
      obtain ⟨ρ, -, huniq⟩ := existsUnique_mem_isTBalancedCode_eq hC (s := 2) (by decide) v
      have hσeq : σ = ρ := huniq σ ⟨hσ,
        fun j hj ↦ by
          rcases (by omega : j.val = 0 ∨ j.val = 1) with h' | h'
          · have : j = 0 := Fin.ext h'; subst this; rfl
          · have : j = 1 := Fin.ext h'; subst this; rfl,
        fun j hj ↦ absurd hj (by omega)⟩
      have hτeq : τ = ρ := huniq τ ⟨hτ,
        fun j hj ↦ by
          rcases (by omega : j.val = 0 ∨ j.val = 1) with h' | h'
          · have : j = 0 := Fin.ext h'; subst this; exact h0.symm
          · have : j = 1 := Fin.ext h'; subst this; exact h1.symm,
        fun j hj ↦ absurd hj (by omega)⟩
      exact hne (hσeq.trans hτeq.symm)
    · intro hpair
      have h2 : σ 2 = τ 2 := (Prod.ext_iff.mp hpair).1
      have h3 : σ 3 = τ 3 := (Prod.ext_iff.mp hpair).2
      have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
      let v : Fin 2 ↪ Fin 4 :=
        ⟨fun j ↦ if j = 0 then σ 2 else σ 3, fun j₁ j₂ h ↦ by
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exact (h23 h).elim
          · exact (h23 h.symm).elim
          · rfl⟩
      obtain ⟨ρ, -, huniq⟩ := existsUnique_mem_isTBalancedCode_eq hC (s := 0) (by decide) v
      have hσeq : σ = ρ := huniq σ ⟨hσ,
        fun j hj ↦ absurd hj (by omega),
        fun j hj ↦ by
          rcases (by omega : j.val = 2 ∨ j.val = 3) with h' | h'
          · have : j = 2 := Fin.ext h'; subst this; rfl
          · have : j = 3 := Fin.ext h'; subst this; rfl⟩
      have hτeq : τ = ρ := huniq τ ⟨hτ,
        fun j hj ↦ absurd hj (by omega),
        fun j hj ↦ by
          rcases (by omega : j.val = 2 ∨ j.val = 3) with h' | h'
          · have : j = 2 := Fin.ext h'; subst this; exact h2.symm
          · have : j = 3 := Fin.ext h'; subst this; exact h3.symm⟩
      exact hne (hσeq.trans hτeq.symm)

end OptStructure

end Papers.arxiv_2405_14228

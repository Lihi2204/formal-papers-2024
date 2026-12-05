module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Walter, Omer Sabary, Antonia
   Wachter-Zeh, Eitan Yaakobi, "Coding for Composite DNA to Correct Substitutions, Strand
   Losses, and Deletions", arXiv:2404.12868 (v1), https://arxiv.org/abs/2404.12868v1, DOI:
   https://doi.org/10.1109/ISIT57864.2024.10619202. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_12868/README.md.
-/

public import PaperLib.InformationTheory.Coding.DeletionCode
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2404_12868.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Substitution-Correcting and Strand-Loss-Correcting Composite DNA Codes

This module formalizes Sections 3 and 4
of Walter, Sabary, Wachter-Zeh, and Yaakobi (*"Coding for Composite DNA to Correct Substitutions,
Strand Losses, and Deletions"*, `arXiv:2404.12868v1`):
1. **Substitution errors and $L_1$ equivalence**: characterization of
   disjoint substitution error balls $B_t^{\mathbb{S}}(\mathbf{x}) \cap B_t^{\mathbb{S}}(\mathbf{y})
   = \emptyset$ via $d_1(\mathbf{x}, \mathbf{y}) \ge 2t + 1$, equivalence of
   $t$-substitution-correcting codes with $L_1$-codes of minimum distance $2t + 1$, and the
   extremal cardinality identity $A_n^{\mathbb{S}}(M, t) = A_n^{L_1}(M + 1, 2t + 1)$.
2. **Strand losses and $L_\infty$ equivalence**: characterization of
   disjoint strand-loss error balls
   $B_t^{\mathbb{L}}(\mathbf{x}) \cap B_t^{\mathbb{L}}(\mathbf{y}) = \emptyset$ via
   $d_\infty(\mathbf{x}, \mathbf{y}) \ge t + 1$ (for $t \le M$, matching
   `\label{def:strandloss}`), and equivalence of $t$-strand-loss-correcting codes with
   $L_\infty$-codes of minimum distance $t + 1$.
3. **Box-partition upper bound**: equality
   $A_n^{\mathbb{L}}(M, t) = A_n^{L_\infty}(M + 1, t + 1)$, explicit box-partition decomposition
   over $\lceil (M + 1) / (t + 1) \rceil^n$ boxes of unit capacity, the upper bound
   $A_n^{\mathbb{L}}(M, t) \le \lceil (M + 1) / (t + 1) \rceil^n$, and the combined statement
   `maxStrandLossCodeCard_eq_and_le`.
4. **Optimal code construction**:
   the residue code $\mathcal{C}_t^{\mathbb{L}} = \{\mathbf{c} \in [0, M]^n : c_j \equiv 0
   \pmod{t + 1}\}$, proof that $\mathcal{C}_t^{\mathbb{L}}$ corrects $t$ strand losses, exact
   cardinality $|\mathcal{C}_t^{\mathbb{L}}| = \lceil (M + 1) / (t + 1) \rceil^n$, exact
   extremal formula $A_n^{\mathbb{L}}(M, t) = \lceil (M + 1) / (t + 1) \rceil^n$, and a concrete
   intended-domain witness at $M = 5, n = 3, t = 1$.

## Main declarations

* `Papers.arxiv_2404_12868.finL1Dist_ge_iff_disjoint_subBall`: $L_1$-ball disjointness equivalence
  $2t + 1 \le d_1(\mathbf{x}, \mathbf{y}) \iff
  \mathrm{Disjoint}(B_t^{\mathbb{S}}(\mathbf{x}), B_t^{\mathbb{S}}(\mathbf{y}))$.
* `Papers.arxiv_2404_12868.isSubCode_iff_isL1Code`: equivalence between `IsSubCode M n t C` and
  `Coding.IsL1Code C (2 * t + 1)`.
* `Papers.arxiv_2404_12868.maxSubCodeCard_eq_maxL1CodeCard`: extremal cardinality identity
  $A_n^{\mathbb{S}}(M, t) = A_n^{L_1}(M + 1, 2t + 1)$.
* `Papers.arxiv_2404_12868.isSubCode_two_two_one_witness`: concrete witness at
  $M = 2, n = 2, t = 1$ with cardinality $2$.
* `Papers.arxiv_2404_12868.finLInfDist_ge_iff_disjoint_strandLossBall`: $L_\infty$-ball
  disjointness equivalence $t + 1 \le d_\infty(\mathbf{x}, \mathbf{y}) \iff
  \mathrm{Disjoint}(B_t^{\mathbb{L}}(\mathbf{x}), B_t^{\mathbb{L}}(\mathbf{y}))$ for $t \le M$.
* `Papers.arxiv_2404_12868.isStrandLossCode_iff_isLInfCode`: equivalence between
  `IsStrandLossCode M n t C` and `Coding.IsLInfCode C (t + 1)` for $t \le M$.
* `Papers.arxiv_2404_12868.maxStrandLossCodeCard_eq_maxLInfCodeCard`,
  `Papers.arxiv_2404_12868.strandLossBox`,
  `Papers.arxiv_2404_12868.maxErrorCodeCardOn_strandLossBox_eq_one`,
  `Papers.arxiv_2404_12868.strandLossBox_partition_bound`,
  `Papers.arxiv_2404_12868.maxStrandLossCodeCard_le_ceil_div_pow`,
  `Papers.arxiv_2404_12868.maxStrandLossCodeCard_eq_and_le`: box-partition upper bound
  $A_n^{\mathbb{L}}(M, t) = A_n^{L_\infty}(M + 1, t + 1) \le \lceil (M + 1) / (t + 1) \rceil^n$.
* `Papers.arxiv_2404_12868.strandLossCode`,
  `Papers.arxiv_2404_12868.strandLossCode_isStrandLossCode`,
  `Papers.arxiv_2404_12868.ncard_strandLossCode_eq`,
  `Papers.arxiv_2404_12868.ncard_strandLossCode_eq_maxStrandLossCodeCard`,
  `Papers.arxiv_2404_12868.maxStrandLossCodeCard_eq_ceil_div_pow`: optimal strand-loss code
  construction and exact extremal cardinality formula.
* `Papers.arxiv_2404_12868.strandLossCode_five_three_one_witness`: concrete witness at
  $M = 5, n = 3, t = 1$ with cardinality $27$.

## Source correspondence

* `isit-composite-dna.tex` (`arXiv:2404.12868v1`):
  * Section 3 (`\label{sec:substitution}`, lines 360–415):
    * Definition 6 (`\label{def:l1-code}`, lines 363–369) and Claim 7 (`\label{cla:l1-equiv}`,
      lines 371–405): `finL1Dist_ge_iff_disjoint_subBall`.
    * Substitution-to-$L_1$ code equivalence (lines 408–412): `isSubCode_iff_isL1Code`,
      `maxSubCodeCard_eq_maxL1CodeCard`.
  * Section 4 (`\label{sec:strandloss}`, lines 416–537):
    * Definition 8 (`\label{def:linfty-vector}`, lines 421–427) and Claim 9 (`\label{cla:linfty}`,
      lines 429–470): `finLInfDist_ge_iff_disjoint_strandLossBall`,
      `isStrandLossCode_iff_isLInfCode`.
    * Theorem 11 (`\label{the:strandloss-partition}`, lines 491–507):
      `maxStrandLossCodeCard_eq_maxLInfCodeCard`, `strandLossBox`,
      `maxErrorCodeCardOn_strandLossBox_eq_one`, `strandLossBox_partition_bound`,
      `maxStrandLossCodeCard_le_ceil_div_pow`, `maxStrandLossCodeCard_eq_and_le`.
    * Construction A (`\label{con:strandloss}`, lines 511–516): `strandLossCode`.
    * Theorem 12 (`\label{the:strand-loss-code}`, lines 519–529):
      `strandLossCode_isStrandLossCode`.
    * Optimal cardinality (lines 532–536): `ncard_strandLossCode_eq`,
      `ncard_strandLossCode_eq_maxStrandLossCodeCard`, `maxStrandLossCodeCard_eq_ceil_div_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2404_12868

/-! ### Shared binary matrix column-sum helpers -/

private def canonicalColMatrix (K n : ℕ) (w : Fin n → ℕ) :
    Matrix (Fin K) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val < w j then 1 else 0

private lemma colSum_canonicalColMatrix {K n : ℕ} (w : Fin n → ℕ) (hw : ∀ j, w j ≤ K)
    (j : Fin n) :
    (∑ i : Fin K, (canonicalColMatrix K n w i j).val) = w j := by
  simp only [canonicalColMatrix, Matrix.of_apply]
  have hterm : (∑ i : Fin K, (if i.val < w j then (1 : ZMod 2) else 0).val) =
      ∑ i : Fin K, if i.val < w j then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> decide
  rw [hterm, ← Finset.card_filter]
  have hcard : (Finset.univ.filter fun i : Fin K ↦ i.val < w j).card =
      (Finset.univ : Finset (Fin (w j))).card :=
    Finset.card_bij
      (fun (i : Fin K) (hi : i ∈ Finset.univ.filter fun i : Fin K ↦ i.val < w j) ↦
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (w j)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt (hw j)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
  simpa using hcard

/-! ### Substitution errors and $L_1$ equivalence (Section 3) -/

section SubstitutionCodes

private def canonicalMatrix (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    Matrix (Fin M) (Fin n) (ZMod 2) :=
  canonicalColMatrix M n fun j ↦ (x j).val

private lemma canonicalMatrix_mem_matrixSet (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    canonicalMatrix M n x ∈ matrixSet M n x := by
  intro j
  exact colSum_canonicalColMatrix (fun j ↦ (x j).val)
    (fun j ↦ Nat.lt_succ_iff.mp (x j).isLt) j

private lemma zmod_two_natAbs_sub_le (a b c : ZMod 2) :
    ((a.val : ℤ) - (c.val : ℤ)).natAbs ≤
      (if a ≠ b then 1 else 0) + (if c ≠ b then 1 else 0) := by
  revert a b c
  decide

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma finL1Dist_le_sum_matrixEntryHammingDist {M n : ℕ}
    {x y : Fin n → Fin (M + 1)} {X Y R : Matrix (Fin M) (Fin n) (ZMod 2)}
    (hX : X ∈ matrixSet M n x) (hY : Y ∈ matrixSet M n y) :
    Coding.finL1Dist x y ≤ matrixEntryHammingDist X R + matrixEntryHammingDist Y R := by
  rw [Coding.finL1Dist_eq_sum, matrixEntryHammingDist_eq_sum_col,
    matrixEntryHammingDist_eq_sum_col, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hx : ((x j).val : ℤ) = ∑ i : Fin M, ((X i j).val : ℤ) := by
    exact_mod_cast (mem_matrixSet_iff.mp hX j).symm
  have hy : ((y j).val : ℤ) = ∑ i : Fin M, ((Y i j).val : ℤ) := by
    exact_mod_cast (mem_matrixSet_iff.mp hY j).symm
  rw [hx, hy, ← Finset.sum_sub_distrib]
  refine (natAbs_sum_le_sum_natAbs Finset.univ
    (fun i : Fin M ↦ ((X i j).val : ℤ) - ((Y i j).val : ℤ))).trans ?_
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact zmod_two_natAbs_sub_le (X i j) (R i j) (Y i j)

private lemma canonicalColMatrix_ne_iff {M a b : ℕ} (i : Fin M) :
    (if i.val < a then (1 : ZMod 2) else 0) ≠ (if i.val < b then (1 : ZMod 2) else 0) ↔
      min a b ≤ i.val ∧ i.val < max a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases hia : i.val < a <;> by_cases hib : i.val < b
    · simp [hia, hib, show ¬ a ≤ i.val by omega]
    · omega
    · simp [hia, hib, show a ≤ i.val by omega]
    · simp [hia, hib]
  · rw [min_eq_right hba, max_eq_left hba]
    by_cases hia : i.val < a <;> by_cases hib : i.val < b
    · simp [hia, hib, show ¬ b ≤ i.val by omega]
    · simp [hia, hib, show b ≤ i.val by omega]
    · omega
    · simp [hia, hib]

private lemma hammingDist_canonicalMatrix_col {M a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    (Finset.univ.filter fun i : Fin M ↦
      (if i.val < a then (1 : ZMod 2) else 0) ≠
        (if i.val < b then (1 : ZMod 2) else 0)).card = ((a : ℤ) - (b : ℤ)).natAbs := by
  have hfilt : (Finset.univ.filter fun i : Fin M ↦
      (if i.val < a then (1 : ZMod 2) else 0) ≠
        (if i.val < b then (1 : ZMod 2) else 0)) =
      Finset.univ.filter fun i : Fin M ↦ min a b ≤ i.val ∧ i.val < max a b := by
    ext i
    simp [canonicalColMatrix_ne_iff]
  rw [hfilt]
  have hcard : (Finset.univ.filter fun i : Fin M ↦ min a b ≤ i.val ∧ i.val < max a b).card =
      (Finset.univ : Finset (Fin ((a : ℤ) - (b : ℤ)).natAbs)).card :=
    Finset.card_bij
      (fun (i : Fin M)
        (hi : i ∈ Finset.univ.filter fun i : Fin M ↦ min a b ≤ i.val ∧ i.val < max a b) ↦
        (⟨i.val - min a b, by
          have h := (Finset.mem_filter.mp hi).2
          omega⟩ : Fin ((a : ℤ) - (b : ℤ)).natAbs))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h₁ := (Finset.mem_filter.mp hi₁).2
        have h₂ := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val - min a b = i₂.val - min a b := Fin.mk.inj h
        exact Fin.ext (by omega))
      (fun k _ ↦ ⟨⟨min a b + k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (Nat.add_sub_cancel_left _ _)⟩)
  simpa using hcard

private lemma matrixEntryHammingDist_canonicalMatrix (M n : ℕ)
    (x y : Fin n → Fin (M + 1)) :
    matrixEntryHammingDist (canonicalMatrix M n x) (canonicalMatrix M n y) =
      Coding.finL1Dist x y := by
  rw [matrixEntryHammingDist_eq_sum_col, Coding.finL1Dist_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hammingDist]
  simp only [canonicalMatrix, canonicalColMatrix, Matrix.of_apply]
  exact hammingDist_canonicalMatrix_col
    (Nat.lt_succ_iff.mp (x j).isLt) (Nat.lt_succ_iff.mp (y j).isLt)

/-- Disjointness of substitution error balls of radius $t$ is equivalent to $L_1$-distance at
least $2t + 1$. -/
theorem finL1Dist_ge_iff_disjoint_subBall (M n t : ℕ) (x y : Fin n → Fin (M + 1)) :
    2 * t + 1 ≤ Coding.finL1Dist x y ↔ Disjoint (subBall M n t x) (subBall M n t y) := by
  constructor
  · intro hdist
    rw [Set.disjoint_left]
    intro R hx hy
    rw [mem_subBall_iff] at hx hy
    obtain ⟨X, hX, hXR⟩ := hx
    obtain ⟨Y, hY, hYR⟩ := hy
    have hle := finL1Dist_le_sum_matrixEntryHammingDist (R := R) hX hY
    omega
  · intro hdisj
    by_contra hlt
    have hle : Coding.finL1Dist x y ≤ 2 * t := by omega
    let X : Matrix (Fin M) (Fin n) (ZMod 2) := canonicalMatrix M n x
    let Y : Matrix (Fin M) (Fin n) (ZMod 2) := canonicalMatrix M n y
    let S : Finset (Fin M × Fin n) :=
      Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ Y p.1 p.2
    have hScard : S.card ≤ 2 * t := by
      have hcard : S.card = matrixEntryHammingDist X Y := rfl
      rw [hcard, matrixEntryHammingDist_canonicalMatrix]
      exact hle
    obtain ⟨S₁, hS₁sub, hS₁card⟩ :=
      Finset.exists_subset_card_eq (min_le_right t S.card)
    classical
    let R : Matrix (Fin M) (Fin n) (ZMod 2) :=
      Matrix.of fun i j ↦ if (i, j) ∈ S₁ then Y i j else X i j
    have hXR : matrixEntryHammingDist X R ≤ t := by
      rw [matrixEntryHammingDist_def]
      have hsub : (Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2) ⊆ S₁ := by
        rintro ⟨i, j⟩ hp
        have hne : X i j ≠ R i j := (Finset.mem_filter.mp hp).2
        by_contra hpS₁
        have hR : R i j = X i j := by
          dsimp [R]
          split_ifs with h
          · exact absurd h hpS₁
          · rfl
        exact hne hR.symm
      calc (Finset.univ.filter fun p : Fin M × Fin n ↦ X p.1 p.2 ≠ R p.1 p.2).card
          ≤ S₁.card := Finset.card_le_card hsub
        _ = min t S.card := hS₁card
        _ ≤ t := min_le_left t S.card
    have hYR : matrixEntryHammingDist Y R ≤ t := by
      rw [matrixEntryHammingDist_def]
      have hsub :
          (Finset.univ.filter fun p : Fin M × Fin n ↦ Y p.1 p.2 ≠ R p.1 p.2) ⊆ S \ S₁ := by
        rintro ⟨i, j⟩ hp
        have hne : Y i j ≠ R i j := (Finset.mem_filter.mp hp).2
        have hpS₁ : (i, j) ∉ S₁ := by
          intro hmem
          have hR : R i j = Y i j := by
            dsimp [R]
            split_ifs
            rfl
          exact hne hR.symm
        have hR : R i j = X i j := by
          dsimp [R]
          split_ifs
          rfl
        have hpS : (i, j) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), fun h ↦ hne (h.symm.trans hR.symm)⟩
        exact Finset.mem_sdiff.mpr ⟨hpS, hpS₁⟩
      have hsdiff : (S \ S₁).card ≤ t := by
        rw [Finset.card_sdiff_of_subset hS₁sub, hS₁card]
        omega
      exact (Finset.card_le_card hsub).trans hsdiff
    exact Set.disjoint_left.mp hdisj
      (mem_subBall_iff.mpr ⟨X, canonicalMatrix_mem_matrixSet M n x, hXR⟩)
      (mem_subBall_iff.mpr ⟨Y, canonicalMatrix_mem_matrixSet M n y, hYR⟩)

/-- A code in $[0, M]^n$ corrects $t$ substitutions if and only if its minimum $L_1$-distance is
at least $2t + 1$. -/
theorem isSubCode_iff_isL1Code (M n t : ℕ) (C : Set (Fin n → Fin (M + 1))) :
    IsSubCode M n t C ↔ Coding.IsL1Code C (2 * t + 1) := by
  rw [isSubCode_iff, Coding.isL1Code_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  exact (finL1Dist_ge_iff_disjoint_subBall M n t x y).symm

/-- The maximum cardinality of a $t$-substitution-correcting code in $[0, M]^n$ equals
$A_n^{L_1}(M + 1, 2t + 1)$. -/
theorem maxSubCodeCard_eq_maxL1CodeCard (M n t : ℕ) :
    maxSubCodeCard M n t = Coding.maxL1CodeCard (M + 1) n (2 * t + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isSubCode_card_eq_maxSubCodeCard M n t
    have hCL1 : Coding.IsL1Code (C : Set (Fin n → Fin (M + 1))) (2 * t + 1) :=
      (isSubCode_iff_isL1Code M n t (C : Set (Fin n → Fin (M + 1)))).mp hC
    exact hcard ▸ hCL1.card_le_maxL1CodeCard
  · obtain ⟨C, hC, hcard⟩ := Coding.exists_isL1Code_card_eq_maxL1CodeCard (M + 1) n (2 * t + 1)
    have hCsub : IsSubCode M n t (C : Set (Fin n → Fin (M + 1))) :=
      (isSubCode_iff_isL1Code M n t (C : Set (Fin n → Fin (M + 1)))).mpr hC
    exact hcard ▸ hCsub.card_le_maxSubCodeCard

/-- Intended-domain witness: at $M = 2$, $n = 2$, $t = 1$, the two-word code
$\{(0, 0), (2, 1)\} \subseteq [0, 2]^2$ is $1$-substitution-correcting of cardinality $2$. -/
theorem isSubCode_two_two_one_witness :
    IsSubCode 2 2 1 ({![0, 0], ![2, 1]} : Set (Fin 2 → Fin 3)) ∧
      ({![0, 0], ![2, 1]} : Set (Fin 2 → Fin 3)).ncard = 2 := by
  have hne : (![0, 0] : Fin 2 → Fin 3) ≠ ![2, 1] := by
    intro h
    have h0 : (![0, 0] : Fin 2 → Fin 3) 0 = ![2, 1] 0 := congrFun h 0
    revert h0
    decide
  refine ⟨?_, Set.ncard_pair hne⟩
  rw [isSubCode_iff_isL1Code, Coding.isL1Code_iff]
  intro x hx y hy hxy
  rw [Coding.finL1Dist_eq_sum, Fin.sum_univ_two]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · decide
  · decide
  · exact absurd rfl hxy

end SubstitutionCodes

/-! ### Strand-loss errors, $L_\infty$ equivalence, and optimal codes (Section 4) -/

section StrandLossCodes

private lemma zmod_two_val_le_one (z : ZMod 2) : z.val ≤ 1 := by
  revert z
  decide

private lemma colSum_submatrix_bounds {M n t : ℕ} (ht : t ≤ M)
    {x : Fin n → Fin (M + 1)} {X : Matrix (Fin M) (Fin n) (ZMod 2)}
    (hX : X ∈ matrixSet M n x) (ι : Fin (M - t) ↪o Fin M)
    {R : Matrix (Fin (M - t)) (Fin n) (ZMod 2)}
    (hR : ∀ i : Fin (M - t), ∀ j : Fin n, R i j = X (ι i) j) (j : Fin n) :
    (∑ r : Fin (M - t), (R r j).val) ≤ (x j).val ∧
      (x j).val ≤ (∑ r : Fin (M - t), (R r j).val) + t := by
  classical
  let s : Finset (Fin M) := Finset.univ.image ι
  have hsum_img : (∑ r : Fin (M - t), (R r j).val) = ∑ i ∈ s, (X i j).val := by
    rw [Finset.sum_image (fun a _ b _ h ↦ ι.injective h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hR r j]
  have hx_split : (x j).val =
      (∑ i ∈ s, (X i j).val) + ∑ i ∈ Finset.univ \ s, (X i j).val := by
    rw [← mem_matrixSet_iff.mp hX j, ← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
  have hcompl_card : (Finset.univ \ s).card = t := by
    have hscard : s.card = M - t := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
      Fintype.card_fin, hscard]
    omega
  have hcompl_le : (∑ i ∈ Finset.univ \ s, (X i j).val) ≤ t := by
    calc (∑ i ∈ Finset.univ \ s, (X i j).val)
        ≤ ∑ _ ∈ Finset.univ \ s, (1 : ℕ) :=
          Finset.sum_le_sum fun i _ ↦ zmod_two_val_le_one (X i j)
      _ = (Finset.univ \ s).card := by simp
      _ = t := hcompl_card
  omega

/-- Disjointness of $t$-strand-loss error balls is equivalent to $L_\infty$-distance at least
$t + 1$ whenever $t \le M$. -/
theorem finLInfDist_ge_iff_disjoint_strandLossBall {M n t : ℕ} (ht : t ≤ M)
    (x y : Fin n → Fin (M + 1)) :
    t + 1 ≤ Coding.finLInfDist x y ↔
      Disjoint (strandLossBall M n t x) (strandLossBall M n t y) := by
  constructor
  · intro hdist
    rw [Set.disjoint_left]
    intro R hx hy
    rw [mem_strandLossBall_iff] at hx hy
    obtain ⟨_, X, hX, ι₁, hRX⟩ := hx
    obtain ⟨_, Y, hY, ι₂, hRY⟩ := hy
    have hle : Coding.finLInfDist x y ≤ t := by
      rw [Coding.finLInfDist_le_iff]
      intro j
      obtain ⟨hx1, hx2⟩ := colSum_submatrix_bounds ht hX ι₁ hRX j
      obtain ⟨hy1, hy2⟩ := colSum_submatrix_bounds ht hY ι₂ hRY j
      omega
    omega
  · intro hdisj
    by_contra hlt
    have hle : Coding.finLInfDist x y ≤ t := by omega
    let r : Fin n → ℕ := fun j ↦ min (M - t) (min (x j).val (y j).val)
    have hr_le : ∀ j : Fin n, r j ≤ M - t := fun j ↦ min_le_left _ _
    have hx_sub_le : ∀ j : Fin n, (x j).val - r j ≤ t := by
      intro j
      have hxj : (x j).val ≤ M := Nat.lt_succ_iff.mp (x j).isLt
      have hdiff : ((x j).val - (y j).val : ℤ).natAbs ≤ t :=
        (Coding.natAbs_sub_le_finLInfDist x y j).trans hle
      dsimp [r]
      omega
    have hy_sub_le : ∀ j : Fin n, (y j).val - r j ≤ t := by
      intro j
      have hyj : (y j).val ≤ M := Nat.lt_succ_iff.mp (y j).isLt
      have hdiff : ((x j).val - (y j).val : ℤ).natAbs ≤ t :=
        (Coding.natAbs_sub_le_finLInfDist x y j).trans hle
      dsimp [r]
      omega
    let R : Matrix (Fin (M - t)) (Fin n) (ZMod 2) := canonicalColMatrix (M - t) n r
    let Ex : Matrix (Fin t) (Fin n) (ZMod 2) :=
      canonicalColMatrix t n fun j ↦ (x j).val - r j
    let Ey : Matrix (Fin t) (Fin n) (ZMod 2) :=
      canonicalColMatrix t n fun j ↦ (y j).val - r j
    let e : Fin ((M - t) + t) ≃ Fin M := finCongr (Nat.sub_add_cancel ht)
    let ι : Fin (M - t) ↪o Fin M :=
      (Fin.castAddOrderEmb t).trans (Fin.castOrderIso (Nat.sub_add_cancel ht)).toOrderEmbedding
    let X : Matrix (Fin M) (Fin n) (ZMod 2) :=
      Matrix.of fun i j ↦
        Fin.addCases (motive := fun _ ↦ ZMod 2) (fun a ↦ R a j) (fun b ↦ Ex b j) (e.symm i)
    let Y : Matrix (Fin M) (Fin n) (ZMod 2) :=
      Matrix.of fun i j ↦
        Fin.addCases (motive := fun _ ↦ ZMod 2) (fun a ↦ R a j) (fun b ↦ Ey b j) (e.symm i)
    have hXmem : X ∈ matrixSet M n x := by
      intro j
      have hcomp : (∑ i : Fin M, (X i j).val) =
          ∑ k : Fin ((M - t) + t),
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (fun a ↦ R a j) (fun b ↦ Ex b j) k).val := by
        rw [← Equiv.sum_comp e fun i ↦ (X i j).val]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [X]
        rw [e.symm_apply_apply]
      rw [hcomp, Fin.sum_univ_add]
      have hleft : (∑ a : Fin (M - t),
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ R a j) (fun b ↦ Ex b j) (Fin.castAdd t a)).val) = r j := by
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
          (colSum_canonicalColMatrix r hr_le j)
        rw [Fin.addCases_left]
      have hright : (∑ b : Fin t,
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ R a j) (fun b ↦ Ex b j) (Fin.natAdd (M - t) b)).val) =
          (x j).val - r j := by
        refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
          (colSum_canonicalColMatrix (fun j ↦ (x j).val - r j) hx_sub_le j)
        rw [Fin.addCases_right]
      rw [hleft, hright]
      have hrx : r j ≤ (x j).val := (min_le_right _ _).trans (min_le_left _ _)
      omega
    have hYmem : Y ∈ matrixSet M n y := by
      intro j
      have hcomp : (∑ i : Fin M, (Y i j).val) =
          ∑ k : Fin ((M - t) + t),
            (Fin.addCases (motive := fun _ ↦ ZMod 2)
              (fun a ↦ R a j) (fun b ↦ Ey b j) k).val := by
        rw [← Equiv.sum_comp e fun i ↦ (Y i j).val]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [Y]
        rw [e.symm_apply_apply]
      rw [hcomp, Fin.sum_univ_add]
      have hleft : (∑ a : Fin (M - t),
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ R a j) (fun b ↦ Ey b j) (Fin.castAdd t a)).val) = r j := by
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
          (colSum_canonicalColMatrix r hr_le j)
        rw [Fin.addCases_left]
      have hright : (∑ b : Fin t,
          (Fin.addCases (motive := fun _ ↦ ZMod 2)
            (fun a ↦ R a j) (fun b ↦ Ey b j) (Fin.natAdd (M - t) b)).val) =
          (y j).val - r j := by
        refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
          (colSum_canonicalColMatrix (fun j ↦ (y j).val - r j) hy_sub_le j)
        rw [Fin.addCases_right]
      rw [hleft, hright]
      have hry : r j ≤ (y j).val := (min_le_right _ _).trans (min_le_right _ _)
      omega
    have hRX : ∀ a : Fin (M - t), ∀ j : Fin n, R a j = X (ι a) j := by
      intro a j
      have hsymm : e.symm (ι a) = Fin.castAdd t a := Fin.ext rfl
      dsimp [X]
      rw [hsymm, Fin.addCases_left]
    have hRY : ∀ a : Fin (M - t), ∀ j : Fin n, R a j = Y (ι a) j := by
      intro a j
      have hsymm : e.symm (ι a) = Fin.castAdd t a := Fin.ext rfl
      dsimp [Y]
      rw [hsymm, Fin.addCases_left]
    exact Set.disjoint_left.mp hdisj
      (mem_strandLossBall_iff.mpr ⟨ht, X, hXmem, ι, hRX⟩)
      (mem_strandLossBall_iff.mpr ⟨ht, Y, hYmem, ι, hRY⟩)

/-- For $t \le M$, a code in $[0, M]^n$ corrects $t$ strand losses if and only if its minimum
$L_\infty$-distance is at least $t + 1$. -/
theorem isStrandLossCode_iff_isLInfCode {M n t : ℕ} (ht : t ≤ M)
    (C : Set (Fin n → Fin (M + 1))) :
    IsStrandLossCode M n t C ↔ Coding.IsLInfCode C (t + 1) := by
  rw [isStrandLossCode_iff, Coding.isLInfCode_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  exact (finLInfDist_ge_iff_disjoint_strandLossBall ht x y).symm

/-- For $t \le M$, the maximum cardinality of a $t$-strand-loss-correcting code in $[0, M]^n$
equals $A_n^{L_\infty}(M + 1, t + 1)$. -/
theorem maxStrandLossCodeCard_eq_maxLInfCodeCard {M n t : ℕ} (ht : t ≤ M) :
    maxStrandLossCodeCard M n t = Coding.maxLInfCodeCard (M + 1) n (t + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isStrandLossCode_card_eq_maxStrandLossCodeCard M n t
    have hCLInf : Coding.IsLInfCode (C : Set (Fin n → Fin (M + 1))) (t + 1) :=
      (isStrandLossCode_iff_isLInfCode ht (C : Set (Fin n → Fin (M + 1)))).mp hC
    exact hcard ▸ hCLInf.card_le_maxLInfCodeCard
  · obtain ⟨C, hC, hcard⟩ := Coding.exists_isLInfCode_card_eq_maxLInfCodeCard (M + 1) n (t + 1)
    have hCSL : IsStrandLossCode M n t (C : Set (Fin n → Fin (M + 1))) :=
      (isStrandLossCode_iff_isLInfCode ht (C : Set (Fin n → Fin (M + 1)))).mpr hC
    exact hcard ▸ hCSL.card_le_maxStrandLossCodeCard

private lemma ceil_add_one_div_add_one (M t : ℕ) :
    Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) = M / (t + 1) + 1 := by
  have h : Nat.ceil (((M + 1 : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ)) =
      ((M + 1) + (t + 1) - 1) / (t + 1) :=
    Coding.nat_ceil_div_eq_add_sub_div (M + 1) (by omega)
  have hcast : (((t + 1 : ℕ) : ℚ)) = (t : ℚ) + 1 := by push_cast; rfl
  rw [hcast] at h
  rw [h]
  have hsub : M + 1 + (t + 1) - 1 = M + (t + 1) := by omega
  rw [hsub, Nat.add_div_right M (by omega)]

/-- Box $\mathcal{P}_{\mathbf{u}} \subseteq [0, M]^n$ indexed by
$\mathbf{u} \in \{0, \dots, \lceil (M + 1) / (t + 1) \rceil - 1\}^n$ in the box partition of
$[0, M]^n$ for $t$-strand-loss-correcting codes. -/
def strandLossBox (M n t : ℕ)
    (u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)))) :
    Set (Fin n → Fin (M + 1)) :=
  {p : Fin n → Fin (M + 1) |
    ∀ j : Fin n, (u j).val * (t + 1) ≤ (p j).val ∧
      (p j).val ≤ (u j).val * (t + 1) + t}

/-- Definitional unfolding of `strandLossBox`. -/
theorem strandLossBox_def (M n t : ℕ)
    (u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)))) :
    strandLossBox M n t u =
      {p : Fin n → Fin (M + 1) |
        ∀ j : Fin n, (u j).val * (t + 1) ≤ (p j).val ∧
          (p j).val ≤ (u j).val * (t + 1) + t} :=
  rfl

/-- Membership characterization for `strandLossBox`. -/
@[simp, grind =]
theorem mem_strandLossBox_iff {M n t : ℕ}
    {u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)))}
    {p : Fin n → Fin (M + 1)} :
    p ∈ strandLossBox M n t u ↔
      ∀ j : Fin n, (u j).val * (t + 1) ≤ (p j).val ∧
        (p j).val ≤ (u j).val * (t + 1) + t :=
  Iff.rfl

private lemma exists_mem_strandLossBox (M n t : ℕ) (p : Fin n → Fin (M + 1)) :
    ∃ u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1))),
      p ∈ strandLossBox M n t u := by
  refine ⟨fun j ↦ ⟨(p j).val / (t + 1), by
    rw [ceil_add_one_div_add_one]
    have hle : (p j).val / (t + 1) ≤ M / (t + 1) :=
      Nat.div_le_div_right (Nat.lt_succ_iff.mp (p j).isLt)
    omega⟩, fun j ↦ ?_⟩
  have hdiv := Nat.div_add_mod (p j).val (t + 1)
  rw [Nat.mul_comm] at hdiv
  have hmod := Nat.mod_lt (p j).val (by omega : 0 < t + 1)
  dsimp only
  omega

/-- For $t \le M$, each box $\mathcal{P}_{\mathbf{u}}$ contains at most one codeword of any
$t$-strand-loss-correcting code, so $A_n^{\mathbb{L}, \mathbf{u}}(M, t) = 1$. -/
theorem maxErrorCodeCardOn_strandLossBox_eq_one {M n t : ℕ} (ht : t ≤ M)
    (u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)))) :
    maxErrorCodeCardOn (strandLossBall M n t) (strandLossBox M n t u) = 1 := by
  refine le_antisymm ?_ ?_
  · refine maxErrorCodeCardOn_le fun C hsub hCerr ↦ ?_
    rw [Finset.card_le_one]
    intro p hp q hq
    have hpBox : p ∈ strandLossBox M n t u := hsub (Finset.mem_coe.mpr hp)
    have hqBox : q ∈ strandLossBox M n t u := hsub (Finset.mem_coe.mpr hq)
    have hinf : Coding.finLInfDist p q ≤ t := by
      rw [Coding.finLInfDist_le_iff]
      intro j
      obtain ⟨hp1, hp2⟩ := (mem_strandLossBox_iff.mp hpBox) j
      obtain ⟨hq1, hq2⟩ := (mem_strandLossBox_iff.mp hqBox) j
      omega
    by_contra hne
    have hdisj := hCerr p (Finset.mem_coe.mpr hp) q (Finset.mem_coe.mpr hq) hne
    have hge := (finLInfDist_ge_iff_disjoint_strandLossBall ht p q).mpr hdisj
    omega
  · let p₀ : Fin n → Fin (M + 1) := fun j ↦ ⟨(u j).val * (t + 1), by
      have hu : (u j).val < M / (t + 1) + 1 := (ceil_add_one_div_add_one M t) ▸ (u j).isLt
      have hmul : (u j).val * (t + 1) ≤ (M / (t + 1)) * (t + 1) :=
        Nat.mul_le_mul_right (t + 1) (by omega)
      have hdiv : (M / (t + 1)) * (t + 1) ≤ M := Nat.div_mul_le_self M (t + 1)
      omega⟩
    have hp₀Box : p₀ ∈ strandLossBox M n t u := by
      intro j
      dsimp [p₀]
      omega
    have hsub : (({p₀} : Finset (Fin n → Fin (M + 1))) : Set (Fin n → Fin (M + 1))) ⊆
        strandLossBox M n t u := by
      intro p hp
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hp
      exact hp ▸ hp₀Box
    have hCerr : IsErrorCode (strandLossBall M n t)
        (({p₀} : Finset (Fin n → Fin (M + 1))) : Set (Fin n → Fin (M + 1))) := by
      simp [isErrorCode_iff]
    calc 1
        = ({p₀} : Finset (Fin n → Fin (M + 1))).card := (Finset.card_singleton p₀).symm
      _ ≤ maxErrorCodeCardOn (strandLossBall M n t) (strandLossBox M n t u) :=
          card_le_maxErrorCodeCardOn hsub hCerr

/-- Explicit box-partition decomposition of $A_n^{\mathbb{L}}(M, t)$ over the
$\lceil (M + 1) / (t + 1) \rceil^n$ boxes $\mathcal{P}_{\mathbf{u}}$. -/
theorem strandLossBox_partition_bound (M n t : ℕ) :
    maxStrandLossCodeCard M n t ≤
      ∑ u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1))),
        maxErrorCodeCardOn (strandLossBall M n t) (strandLossBox M n t u) :=
  maxErrorCodeCard_le_sum_maxErrorCodeCardOn (strandLossBall M n t) Finset.univ
    (strandLossBox M n t) fun p ↦ by
      obtain ⟨u, hu⟩ := exists_mem_strandLossBox M n t p
      exact ⟨u, Finset.mem_univ u, hu⟩

/-- Box-partition upper bound on the maximum cardinality of a $t$-strand-loss-correcting code:
$A_n^{\mathbb{L}}(M, t) \le \lceil (M + 1) / (t + 1) \rceil^n$ for $t \le M$. -/
theorem maxStrandLossCodeCard_le_ceil_div_pow {M n t : ℕ} (ht : t ≤ M) :
    maxStrandLossCodeCard M n t ≤ Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) ^ n := by
  calc maxStrandLossCodeCard M n t
      ≤ ∑ u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1))),
          maxErrorCodeCardOn (strandLossBall M n t) (strandLossBox M n t u) :=
        strandLossBox_partition_bound M n t
    _ = ∑ _u : Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1))), 1 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact maxErrorCodeCardOn_strandLossBox_eq_one ht u
    _ = Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) ^ n := by
        simp

/-- Combined $L_\infty$ reduction and box-partition upper bound: for $t \le M$,
$A_n^{\mathbb{L}}(M, t) = A_n^{L_\infty}(M + 1, t + 1) \le
\lceil (M + 1) / (t + 1) \rceil^n$. -/
theorem maxStrandLossCodeCard_eq_and_le {M n t : ℕ} (ht : t ≤ M) :
    maxStrandLossCodeCard M n t = Coding.maxLInfCodeCard (M + 1) n (t + 1) ∧
      maxStrandLossCodeCard M n t ≤ Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) ^ n :=
  ⟨maxStrandLossCodeCard_eq_maxLInfCodeCard ht, maxStrandLossCodeCard_le_ceil_div_pow ht⟩

/-- The optimal $t$-strand-loss-correcting code
$\mathcal{C}_t^{\mathbb{L}} = \{\mathbf{c} \in [0, M]^n : c_j \equiv 0 \pmod{t + 1}\}$. -/
def strandLossCode (M n t : ℕ) : Set (Fin n → Fin (M + 1)) :=
  {c | ∀ j : Fin n, (c j).val % (t + 1) = 0}

/-- Definitional unfolding of `strandLossCode`. -/
theorem strandLossCode_def (M n t : ℕ) :
    strandLossCode M n t =
      {c : Fin n → Fin (M + 1) | ∀ j : Fin n, (c j).val % (t + 1) = 0} :=
  rfl

/-- Membership characterization for `strandLossCode`. -/
@[simp, grind =]
theorem mem_strandLossCode_iff {M n t : ℕ} {c : Fin n → Fin (M + 1)} :
    c ∈ strandLossCode M n t ↔ ∀ j : Fin n, (c j).val % (t + 1) = 0 :=
  Iff.rfl

/-- For $t \le M$, $\mathcal{C}_t^{\mathbb{L}}$ is a $t$-strand-loss-correcting code. -/
theorem strandLossCode_isStrandLossCode {M n t : ℕ} (ht : t ≤ M) :
    IsStrandLossCode M n t (strandLossCode M n t) := by
  rw [isStrandLossCode_iff_isLInfCode ht, Coding.isLInfCode_iff]
  intro x hx y hy hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hval : (x j).val ≠ (y j).val := fun h ↦ hj (Fin.ext h)
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero ((mem_strandLossCode_iff.mp hx) j)
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero ((mem_strandLossCode_iff.mp hy) j)
  have hab : a ≠ b := by
    intro h
    apply hval
    rw [ha, hb, h]
  have habs_pos : 1 ≤ ((a : ℤ) - (b : ℤ)).natAbs := by omega
  have hmul_abs : (((x j).val : ℤ) - ((y j).val : ℤ)).natAbs =
      (t + 1) * ((a : ℤ) - (b : ℤ)).natAbs := by
    have hsub : ((x j).val : ℤ) - ((y j).val : ℤ) =
        ((t + 1 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      rw [ha, hb]
      push_cast
      ring
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
  calc t + 1
      = (t + 1) * 1 := (mul_one (t + 1)).symm
    _ ≤ (t + 1) * ((a : ℤ) - (b : ℤ)).natAbs := Nat.mul_le_mul_left (t + 1) habs_pos
    _ = (((x j).val : ℤ) - ((y j).val : ℤ)).natAbs := hmul_abs.symm
    _ ≤ Coding.finLInfDist x y := Coding.natAbs_sub_le_finLInfDist x y j

private def strandLossCodeFinsetEquiv (M n t : ℕ) :
    (Fin n → Fin (Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)))) ≃
      ↥(Finset.univ.filter fun c : Fin n → Fin (M + 1) ↦
        ∀ j : Fin n, (c j).val % (t + 1) = 0) where
  toFun u := ⟨fun j ↦ ⟨(u j).val * (t + 1), by
      have hu : (u j).val < M / (t + 1) + 1 := (ceil_add_one_div_add_one M t) ▸ (u j).isLt
      have hmul : (u j).val * (t + 1) ≤ (M / (t + 1)) * (t + 1) :=
        Nat.mul_le_mul_right (t + 1) (by omega)
      have hdiv : (M / (t + 1)) * (t + 1) ≤ M := Nat.div_mul_le_self M (t + 1)
      omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ Nat.mul_mod_left (u j).val (t + 1)⟩⟩
  invFun c j := ⟨(c.1 j).val / (t + 1), by
    rw [ceil_add_one_div_add_one]
    have hle : (c.1 j).val / (t + 1) ≤ M / (t + 1) :=
      Nat.div_le_div_right (Nat.lt_succ_iff.mp (c.1 j).isLt)
    omega⟩
  left_inv u := by
    ext j
    exact Nat.mul_div_cancel (u j).val (Nat.succ_pos t)
  right_inv c := by
    apply Subtype.ext
    ext j
    exact Nat.div_mul_cancel
      (Nat.dvd_of_mod_eq_zero ((Finset.mem_filter.mp c.2).2 j))

/-- Exact cardinality of $\mathcal{C}_t^{\mathbb{L}}$:
$|\mathcal{C}_t^{\mathbb{L}}| = \lceil (M + 1) / (t + 1) \rceil^n$. -/
theorem ncard_strandLossCode_eq (M n t : ℕ) :
    (strandLossCode M n t).ncard = Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) ^ n := by
  let F : Finset (Fin n → Fin (M + 1)) :=
    Finset.univ.filter fun c : Fin n → Fin (M + 1) ↦ ∀ j : Fin n, (c j).val % (t + 1) = 0
  have hset : strandLossCode M n t = (F : Set (Fin n → Fin (M + 1))) := by
    ext c
    simp [F, mem_strandLossCode_iff]
  rw [hset, Set.ncard_coe_finset, ← Fintype.card_coe,
    Fintype.card_congr (strandLossCodeFinsetEquiv M n t).symm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- For $t \le M$, $\mathcal{C}_t^{\mathbb{L}}$ attains the maximum cardinality
$A_n^{\mathbb{L}}(M, t)$. -/
theorem ncard_strandLossCode_eq_maxStrandLossCodeCard {M n t : ℕ} (ht : t ≤ M) :
    (strandLossCode M n t).ncard = maxStrandLossCodeCard M n t := by
  refine le_antisymm ?_ ?_
  · exact (strandLossCode_isStrandLossCode ht).ncard_le_maxStrandLossCodeCard
  · rw [ncard_strandLossCode_eq]
    exact maxStrandLossCodeCard_le_ceil_div_pow ht

/-- Exact extremal cardinality of a $t$-strand-loss-correcting code in $[0, M]^n$ for $t \le M$:
$A_n^{\mathbb{L}}(M, t) = \lceil (M + 1) / (t + 1) \rceil^n$. -/
theorem maxStrandLossCodeCard_eq_ceil_div_pow {M n t : ℕ} (ht : t ≤ M) :
    maxStrandLossCodeCard M n t = Nat.ceil (((M + 1 : ℕ) : ℚ) / (t + 1)) ^ n := by
  rw [← ncard_strandLossCode_eq_maxStrandLossCodeCard ht, ncard_strandLossCode_eq]

/-- Intended-domain witness: at $M = 5$, $n = 3$, $t = 1$, $\mathcal{C}_1^{\mathbb{L}}$ is a
$1$-strand-loss-correcting code of cardinality $27 = A_3^{\mathbb{L}}(5, 1)$. -/
theorem strandLossCode_five_three_one_witness :
    IsStrandLossCode 5 3 1 (strandLossCode 5 3 1) ∧
      (strandLossCode 5 3 1).ncard = 27 ∧
      maxStrandLossCodeCard 5 3 1 = 27 := by
  have hcode : IsStrandLossCode 5 3 1 (strandLossCode 5 3 1) :=
    strandLossCode_isStrandLossCode (by omega)
  have hceil : Nat.ceil (((5 + 1 : ℕ) : ℚ) / ((1 : ℕ) + 1)) ^ 3 = 27 := by
    rw [ceil_add_one_div_add_one]
    norm_num
  have hncard : (strandLossCode 5 3 1).ncard = 27 := by
    rw [ncard_strandLossCode_eq, hceil]
  have hmax : maxStrandLossCodeCard 5 3 1 = 27 := by
    rw [maxStrandLossCodeCard_eq_ceil_div_pow (by omega), hceil]
  exact ⟨hcode, hncard, hmax⟩

end StrandLossCodes

end Papers.arxiv_2404_12868

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2408_02424.TypeBInversions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mahonian Numbers of Type $B$, Generating Functions, and Recurrences

This module formalizes the Mahonian numbers of type $B$, $i_B(n, k) = |I_B(n, k)|$, from Section 2
of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`):

- Finite fiber `typeBInvSet n k` ($I_B(n, k)$), Mahonian number `typeBMahonian n k` ($i_B(n, k)$),
  and total inversion count `totalTypeBInv n` ($\mathcal{B}_n$).
- Generating function identities `sum_signedPerm_pow_typeBInv`, `sum_signedPerm_pow_flagMajorIndex`,
  equidistribution `sum_signedPerm_pow_typeBInv_eq_flagMajorIndex`, and row generating polynomial
  `sum_range_typeBMahonian_mul_pow`.
- Total type-$B$ inversion formulas `totalTypeBInv_eq` ($\mathcal{B}_n = 2^{n - 1} n^2 n!$),
  `totalTypeBInv_rec`, and `totalTypeBInv_eq_sum_mul_typeBMahonian`.
- Balls-in-boxes interpretation `typeBMahonian_eq_card_boundedWeakCompositions`, symmetry
  `typeBMahonian_symm`, sum recurrence `typeBMahonian_sum_rec`, four-term recurrence
  `typeBMahonian_sub_rec`, strict positivity `typeBMahonian_pos_of_le_sq`, and explicit verification
  of Table 1 (`table1_row1`, `table1_row2`, `table1_row3`, `table1_row4`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 311–402):
- Generating functions of $\mathrm{inv}_B$ and $\mathrm{fmaj}$:
  `sum_signedPerm_pow_typeBInv`, `sum_signedPerm_pow_flagMajorIndex`,
  `sum_signedPerm_pow_typeBInv_eq_flagMajorIndex`, `sum_range_typeBMahonian_mul_pow`.
- Total type-$B$ inversions $\mathcal{B}_n$: `totalTypeBInv`,
  `totalTypeBInv_eq`, `totalTypeBInv_rec`, `totalTypeBInv_eq_sum_mul_typeBMahonian`.
- Symmetry, recurrences, positivity, and Table 1:
  `typeBMahonian_eq_card_boundedWeakCompositions`, `typeBMahonian_symm`,
  `typeBMahonian_sum_rec`, `typeBMahonian_sub_rec`, `typeBMahonian_pos_of_le_sq`,
  `table1_row1`–`table1_row4`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

section TypeBMahonianAndIdentities

/-- The finite set $I_B(n, k)$ of signed permutations `π : SignedPerm n` having exactly `k`
inversions of type $B$. -/
def typeBInvSet (n : ℕ) (k : ℤ) : Finset (SignedPerm n) :=
  Finset.univ.filter fun π ↦ (typeBInv π : ℤ) = k

lemma typeBInvSet_def (n : ℕ) (k : ℤ) :
    typeBInvSet n k = Finset.univ.filter fun π ↦ (typeBInv π : ℤ) = k := by
  rfl

@[simp, grind =] theorem mem_typeBInvSet_iff {n : ℕ} {k : ℤ} {π : SignedPerm n} :
    π ∈ typeBInvSet n k ↔ (typeBInv π : ℤ) = k := by
  simp [typeBInvSet_def]

/-- The Mahonian number of type $B$, $i_B(n, k) = |I_B(n, k)|$, counting signed permutations in
`SignedPerm n` with `k` inversions of type $B$. -/
def typeBMahonian (n : ℕ) (k : ℤ) : ℕ :=
  #(typeBInvSet n k)

lemma typeBMahonian_def (n : ℕ) (k : ℤ) : typeBMahonian n k = #(typeBInvSet n k) := by
  rfl

/-- The total number of type-$B$ inversions $\mathcal{B}_n = \sum_{\pi \in B_n} \mathrm{inv}_B(\pi)$
across all signed permutations of length `n`. -/
def totalTypeBInv (n : ℕ) : ℕ :=
  ∑ π : SignedPerm n, typeBInv π

lemma totalTypeBInv_def (n : ℕ) : totalTypeBInv n = ∑ π : SignedPerm n, typeBInv π := by
  rfl

/-- `typeBInvSet n k` is empty whenever `k < 0`. -/
theorem typeBInvSet_eq_empty_of_lt_zero {n : ℕ} {k : ℤ} (hk : k < 0) :
    typeBInvSet n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_typeBInvSet_iff] at hπ
  omega

/-- `typeBInvSet n k` is empty whenever `n ^ 2 < k`. -/
theorem typeBInvSet_eq_empty_of_sq_lt {n : ℕ} {k : ℤ} (hk : (n ^ 2 : ℤ) < k) :
    typeBInvSet n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_typeBInvSet_iff] at hπ
  have hle : (typeBInv π : ℤ) ≤ (n ^ 2 : ℤ) := by exact_mod_cast typeBInv_le_sq π
  omega

/-- `typeBMahonian n k = 0` whenever `k < 0`. -/
theorem typeBMahonian_eq_zero_of_lt_zero {n : ℕ} {k : ℤ} (hk : k < 0) :
    typeBMahonian n k = 0 := by
  rw [typeBMahonian_def, typeBInvSet_eq_empty_of_lt_zero hk, Finset.card_empty]

/-- `typeBMahonian n k = 0` whenever `n ^ 2 < k`. -/
theorem typeBMahonian_eq_zero_of_sq_lt {n : ℕ} {k : ℤ} (hk : (n ^ 2 : ℤ) < k) :
    typeBMahonian n k = 0 := by
  rw [typeBMahonian_def, typeBInvSet_eq_empty_of_sq_lt hk, Finset.card_empty]

@[simp] theorem typeBInvSet_zero (n : ℕ) : typeBInvSet n 0 = {1} := by
  ext π
  simp

/-- Every row of the Mahonian triangle of type $B$ starts with $i_B(n, 0) = 1$. -/
@[simp] theorem typeBMahonian_zero_right (n : ℕ) : typeBMahonian n 0 = 1 := by
  rw [typeBMahonian_def, typeBInvSet_zero, Finset.card_singleton]

@[simp] theorem typeBMahonian_zero_left (k : ℤ) :
    typeBMahonian 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact typeBMahonian_eq_zero_of_lt_zero hlt
    · exact typeBMahonian_eq_zero_of_sq_lt (by simpa using hgt)

private lemma sum_pi_fin_pow {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (q : R),
      (∑ f : (j : Fin n) → Fin (2 * j.1 + 2), q ^ (∑ j : Fin n, (f j).1)) =
        ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (2 * i)
  | 0, q => by
    have huniq : Unique ((j : Fin 0) → Fin (2 * j.1 + 2)) :=
      { default := fun j ↦ Fin.elim0 j
        uniq := fun f ↦ funext fun j ↦ Fin.elim0 j }
    rw [Fintype.sum_unique]
    simp
  | d + 1, q => by
    let e : (((i : Fin d) → Fin (2 * i.1 + 2)) × Fin (2 * d + 2)) ≃
        ((j : Fin (d + 1)) → Fin (2 * j.1 + 2)) :=
      { toFun := fun gr ↦ Fin.lastCases gr.2 gr.1
        invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last d))
        left_inv := fun ⟨g, r⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j }
    rw [← Equiv.sum_comp e]
    have hexp : ∀ gr : ((i : Fin d) → Fin (2 * i.1 + 2)) × Fin (2 * d + 2),
        q ^ (∑ j : Fin (d + 1), (e gr j).1) =
          q ^ (∑ i : Fin d, (gr.1 i).1) * q ^ gr.2.1 := by
      intro ⟨g, r⟩
      rw [Fin.sum_univ_castSucc, pow_add]
      simp [e]
    simp_rw [hexp]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_pi_fin_pow d q,
      Fin.sum_univ_eq_sum_range (fun t ↦ q ^ t) (2 * d + 2),
      show 2 * d + 2 = 2 * (d + 1) by omega, ← QAnalogue.qInt_def,
      Finset.prod_Icc_succ_top (Nat.succ_pos d)]

/-- Generating function of `typeBInv` over `SignedPerm n`:
$\sum_{\pi \in B_n} q^{\mathrm{inv}_B(\pi)} = \prod_{i = 1}^n [2i]_q$. -/
theorem sum_signedPerm_pow_typeBInv {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ π : SignedPerm n, q ^ typeBInv π) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (2 * i) := by
  rw [← Equiv.sum_comp (typeBInvTableEquiv n).symm]
  simp_rw [typeBInv_typeBInvTableEquiv_symm]
  exact sum_pi_fin_pow n q

/-- Generating function of `flagMajorIndex` over `SignedPerm n`:
$\sum_{\pi \in B_n} q^{\mathrm{fmaj}(\pi)} = \prod_{i = 1}^n [2i]_q$. -/
theorem sum_signedPerm_pow_flagMajorIndex {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ π : SignedPerm n, q ^ flagMajorIndex π) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (2 * i) := by
  rw [← Equiv.sum_comp (adinEquiv n)]
  simp_rw [flagMajorIndex_adinEquiv]
  exact sum_pi_fin_pow n q

/-- Equidistribution of `typeBInv` ($\mathrm{inv}_B$) and `flagMajorIndex` ($\mathrm{fmaj}$) over
`SignedPerm n`. -/
theorem sum_signedPerm_pow_typeBInv_eq_flagMajorIndex {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ π : SignedPerm n, q ^ typeBInv π) = ∑ π : SignedPerm n, q ^ flagMajorIndex π := by
  rw [sum_signedPerm_pow_typeBInv, sum_signedPerm_pow_flagMajorIndex]

/-- Row generating function for the Mahonian numbers of type $B$:
$\sum_{k = 0}^{n^2} i_B(n, k) q^k = \prod_{j = 1}^n \sum_{t = 0}^{2j - 1} q^t$. -/
theorem sum_range_typeBMahonian_mul_pow {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ k ∈ Finset.range (n ^ 2 + 1), (typeBMahonian n k : R) * q ^ k) =
      ∏ j ∈ Finset.Icc 1 n, ∑ t ∈ Finset.range (2 * j), q ^ t := by
  have hfib : (∑ k ∈ Finset.range (n ^ 2 + 1), (typeBMahonian n k : R) * q ^ k) =
      ∑ π : SignedPerm n, q ^ typeBInv π := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun π : SignedPerm n ↦ typeBInv π) (t := Finset.range (n ^ 2 + 1))
      (fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (typeBInv_le_sq π)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : Finset.univ.filter (fun π : SignedPerm n ↦ typeBInv π = k) =
        typeBInvSet n (k : ℤ) := by
      ext π; simp
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π : SignedPerm n ↦ typeBInv π = k),
          q ^ typeBInv π =
        ∑ _π ∈ typeBInvSet n (k : ℤ), q ^ k := by
      rw [← hset]
      exact Finset.sum_congr rfl fun π hπ ↦ by
        rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, typeBMahonian_def]
  rw [hfib, sum_signedPerm_pow_typeBInv]
  exact Finset.prod_congr rfl fun j _ ↦ QAnalogue.qInt_def q (2 * j)

@[simp] theorem totalTypeBInv_zero : totalTypeBInv 0 = 0 := by
  rw [totalTypeBInv_def]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have h0 : typeBInv π ≤ 0 ^ 2 := typeBInv_le_sq π
  omega

/-- Closed-form formula $\mathcal{B}_n = 2^{n - 1} n^2 n!$ for the total number of type-$B$
inversions across `SignedPerm n` for `1 ≤ n`. -/
theorem totalTypeBInv_eq {n : ℕ} (hn : 1 ≤ n) :
    totalTypeBInv n = 2 ^ (n - 1) * n ^ 2 * n.factorial := by
  have h2 : 2 * totalTypeBInv n = 2 ^ n * n.factorial * n ^ 2 := by
    calc
      2 * totalTypeBInv n
        = totalTypeBInv n + totalTypeBInv n := Nat.two_mul _
      _ = (∑ π : SignedPerm n, typeBInv (longestTypeBElem n * π)) +
            ∑ π : SignedPerm n, typeBInv π := by
          rw [totalTypeBInv_def, ← Equiv.sum_comp (Equiv.mulLeft (longestTypeBElem n))]
          rfl
      _ = ∑ π : SignedPerm n, (typeBInv (longestTypeBElem n * π) + typeBInv π) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _π : SignedPerm n, n ^ 2 :=
          Finset.sum_congr rfl fun π _ ↦ typeBInv_longestTypeBElem_mul_add π
      _ = Fintype.card (SignedPerm n) * n ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 ^ n * n.factorial * n ^ 2 := by rw [SignedPerm.card_eq]
  apply Nat.mul_left_cancel Nat.zero_lt_two
  rw [h2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [add_comm 1 m, pow_succ']
  ring

@[simp] theorem totalTypeBInv_one : totalTypeBInv 1 = 1 := by
  rw [totalTypeBInv_eq le_rfl]
  norm_num

/-- Linear recurrence $\mathcal{B}_n = 2^{n - 1} n! (2n - 1) + 2n \mathcal{B}_{n - 1}$ for
`2 ≤ n`. -/
theorem totalTypeBInv_rec {n : ℕ} (hn : 2 ≤ n) :
    totalTypeBInv n =
      2 ^ (n - 1) * n.factorial * (2 * n - 1) + 2 * n * totalTypeBInv (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hn1 : 1 ≤ 2 + d := by omega
  have hn0 : 1 ≤ 2 + d - 1 := by omega
  rw [totalTypeBInv_eq hn1, totalTypeBInv_eq hn0]
  have hsub1 : 2 + d - 1 = d + 1 := by omega
  have hsub2 : d + 1 - 1 = d := by omega
  have h2n : 2 * (2 + d) - 1 = 2 * d + 3 := by omega
  have hfac : (2 + d).factorial = (d + 2) * (d + 1).factorial := by
    rw [show 2 + d = (d + 1) + 1 by omega, Nat.factorial_succ]
  rw [hsub1, hsub2, h2n, hfac, pow_succ' 2 d]
  ring

/-- Weighted row-sum identity $\mathcal{B}_n = \sum_{k = 0}^{n^2} k \, i_B(n, k)$. -/
theorem totalTypeBInv_eq_sum_mul_typeBMahonian (n : ℕ) :
    totalTypeBInv n = ∑ k ∈ Finset.range (n ^ 2 + 1), k * typeBMahonian n k := by
  rw [totalTypeBInv_def, ← Finset.sum_fiberwise_of_maps_to
    (g := fun π : SignedPerm n ↦ typeBInv π) (t := Finset.range (n ^ 2 + 1))
    (fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (typeBInv_le_sq π)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : Finset.univ.filter (fun π : SignedPerm n ↦ typeBInv π = k) =
      typeBInvSet n (k : ℤ) := by
    ext π; simp
  have hcongr : ∑ π ∈ Finset.univ.filter (fun π : SignedPerm n ↦ typeBInv π = k), typeBInv π =
      ∑ _π ∈ typeBInvSet n (k : ℤ), k := by
    rw [← hset]
    exact Finset.sum_congr rfl fun π hπ ↦ (Finset.mem_filter.mp hπ).2
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, typeBMahonian_def]

/-- Balls-in-boxes interpretation of Mahonian numbers of type $B$: `typeBMahonian n k` equals the
number of capacity-bounded weak compositions of `k` into `n` boxes where box `j` (`0 ≤ j < n`) holds
at most `2 * j + 1` balls (`2j - 1` in $1$-indexed numbering). -/
theorem typeBMahonian_eq_card_boundedWeakCompositions (n k : ℕ) :
    typeBMahonian n k =
      #(Combinatorics.boundedWeakCompositions (fun j : Fin n ↦ 2 * j.1 + 1) k) := by
  rw [typeBMahonian_def]
  refine Finset.card_bij (fun π _ j ↦ typeBInvAtPos π j) (fun π hπ ↦ ?_) (fun π₁ _ π₂ _ h ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [mem_typeBInvSet_iff] at hπ
    have hnat : typeBInv π = k := by exact_mod_cast hπ
    exact Combinatorics.mem_boundedWeakCompositions_iff.mpr
      ⟨fun j ↦ typeBInvAtPos_le π j, by rwa [← typeBInv_def]⟩
  · apply (typeBInvTableEquiv n).injective
    funext j
    ext
    rw [typeBInvTableEquiv_apply_val, typeBInvTableEquiv_apply_val]
    exact congrFun h j
  · rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    let f : (j : Fin n) → Fin (2 * j.1 + 2) := fun j ↦ ⟨x j, Nat.lt_succ_of_le (hle j)⟩
    refine ⟨(typeBInvTableEquiv n).symm f, ?_, ?_⟩
    · rw [mem_typeBInvSet_iff, typeBInv_typeBInvTableEquiv_symm]
      exact_mod_cast hsum
    · funext j
      exact typeBInvAtPos_typeBInvTableEquiv_symm f j

/-- Strict positivity: `0 < typeBMahonian n k` whenever `0 ≤ k ≤ n ^ 2`. -/
theorem typeBMahonian_pos_of_le_sq {n k : ℕ} (hk : k ≤ n ^ 2) :
    0 < typeBMahonian n k := by
  rw [typeBMahonian_eq_card_boundedWeakCompositions, Finset.card_pos]
  rw [Combinatorics.boundedWeakCompositions_nonempty_iff]
  have hsum : ∀ d : ℕ, ∑ j : Fin d, (2 * j.1 + 1) = d ^ 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  rw [hsum n]
  exact hk

/-- Palindromic symmetry $i_B(n, k) = i_B(n, n^2 - k)$ of Mahonian numbers of type $B$ for all
`n : ℕ` and `k : ℤ`. -/
theorem typeBMahonian_symm (n : ℕ) (k : ℤ) :
    typeBMahonian n k = typeBMahonian n ((n ^ 2 : ℤ) - k) := by
  rw [typeBMahonian_def, typeBMahonian_def]
  refine Finset.card_bij (fun π _ ↦ longestTypeBElem n * π) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun σ hσ ↦ ?_)
  · rw [mem_typeBInvSet_iff] at hπ ⊢
    have hadd : (typeBInv (longestTypeBElem n * π) : ℤ) + (typeBInv π : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add π
    omega
  · rw [mem_typeBInvSet_iff] at hσ
    refine ⟨longestTypeBElem n * σ, ?_, by rw [← mul_assoc, longestTypeBElem_mul_self, one_mul]⟩
    rw [mem_typeBInvSet_iff]
    have hadd : (typeBInv (longestTypeBElem n * σ) : ℤ) + (typeBInv σ : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add σ
    omega

/-- Upper-row sum recurrence $i_B(n + 1, k) = \sum_{j = 0}^{2n + 1} i_B(n, k - j)$ for all
`n : ℕ` and `k : ℤ`. -/
theorem typeBMahonian_sum_rec (n : ℕ) (k : ℤ) :
    typeBMahonian (n + 1) k = ∑ j ∈ Finset.range (2 * (n + 1)), typeBMahonian n (k - j) := by
  let emb : Fin (2 * n + 2) → SignedPerm n ↪ SignedPerm (n + 1) := fun r ↦
    ⟨fun τ ↦ (deleteLastEquiv n).symm (τ, r), fun τ₁ τ₂ h ↦ by
      have hp := (deleteLastEquiv n).symm.injective h
      exact congrArg Prod.fst hp⟩
  have hbij : #(typeBInvSet (n + 1) k) =
      #((Finset.univ : Finset (Fin (2 * n + 2))).biUnion fun r ↦
        (typeBInvSet n (k - (r.1 : ℤ))).map (emb r)) := by
    refine Finset.card_bij (fun π _ ↦ π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun π hπ ↦ ?_)
    · rw [mem_typeBInvSet_iff] at hπ
      rw [Finset.mem_biUnion]
      refine ⟨(deleteLastEquiv n π).2, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
      refine ⟨deleteLast π, ?_, ?_⟩
      · rw [mem_typeBInvSet_iff]
        have hadd := typeBInv_eq_deleteLast_add π
        have hcast : (typeBInv π : ℤ) =
            (typeBInv (deleteLast π) : ℤ) + ((deleteLastEquiv n π).2.1 : ℤ) := by
          simpa [deleteLastEquiv_snd_val] using congrArg (Nat.cast (R := ℤ)) hadd
        omega
      · change (deleteLastEquiv n).symm (deleteLast π, (deleteLastEquiv n π).2) = π
        rw [← deleteLastEquiv_fst π]
        exact (deleteLastEquiv n).symm_apply_apply π
    · rw [Finset.mem_biUnion] at hπ
      rcases hπ with ⟨r, _, hmap⟩
      rcases Finset.mem_map.mp hmap with ⟨τ, hτ, hπeq⟩
      rw [mem_typeBInvSet_iff] at hτ
      refine ⟨π, ?_, rfl⟩
      rw [mem_typeBInvSet_iff, ← hπeq]
      change (typeBInv ((deleteLastEquiv n).symm (τ, r)) : ℤ) = k
      rw [typeBInv_deleteLastEquiv_symm, Nat.cast_add]
      omega
  rw [typeBMahonian_def, hbij, Finset.card_biUnion]
  · simp_rw [Finset.card_map, ← typeBMahonian_def]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ typeBMahonian n (k - (j : ℤ))) (2 * n + 2),
      show 2 * n + 2 = 2 * (n + 1) by omega]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨τ₁, _, hπ₁⟩
    rcases Finset.mem_map.mp h₂ with ⟨τ₂, _, hπ₂⟩
    rw [← hπ₁] at hπ₂
    have heq := (deleteLastEquiv n).symm.injective hπ₂
    exact hne (congrArg Prod.snd heq).symm

/-- Four-term difference recurrence
$i_B(n + 1, k) = i_B(n + 1, k - 1) + i_B(n, k) - i_B(n, k - 2(n + 1))$ in `ℤ` for all `n : ℕ` and
`k : ℤ`. -/
theorem typeBMahonian_sub_rec (n : ℕ) (k : ℤ) :
    (typeBMahonian (n + 1) k : ℤ) =
      typeBMahonian (n + 1) (k - 1) + typeBMahonian n k -
        typeBMahonian n (k - (2 * (n + 1) : ℤ)) := by
  have h1 : (typeBMahonian (n + 1) k : ℤ) =
      (typeBMahonian n k : ℤ) +
        ∑ j ∈ Finset.range (2 * n + 1), (typeBMahonian n (k - 1 - (j : ℤ)) : ℤ) := by
    rw [typeBMahonian_sum_rec n k, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_zero, sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    ring
  have h2 : (typeBMahonian (n + 1) (k - 1) : ℤ) =
      (∑ j ∈ Finset.range (2 * n + 1), (typeBMahonian n (k - 1 - (j : ℤ)) : ℤ)) +
        (typeBMahonian n (k - (2 * (n + 1) : ℤ)) : ℤ) := by
    rw [typeBMahonian_sum_rec n (k - 1), show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
    congr 2
    have hnat : ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by push_cast; ring
    rw [hnat]
    ring
  linarith

@[simp] theorem typeBMahonian_sq (n : ℕ) : typeBMahonian n (n ^ 2 : ℤ) = 1 := by
  have h := typeBMahonian_symm n (n ^ 2 : ℤ)
  simpa using h

@[simp] theorem typeBMahonian_one_one : typeBMahonian 1 1 = 1 := by
  simpa using typeBMahonian_sq 1

/-- Recursive evaluator agreeing with `typeBMahonian n k` for fast Table 1 verification. -/
private def typeBMahonianRec : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j ∈ Finset.range (2 * (n + 1)), typeBMahonianRec n (k - j)

private lemma typeBMahonian_eq_rec : ∀ (n : ℕ) (k : ℤ), typeBMahonian n k = typeBMahonianRec n k
  | 0, k => typeBMahonian_zero_left k
  | n + 1, k => by
    rw [typeBMahonian_sum_rec, typeBMahonianRec]
    exact Finset.sum_congr rfl fun j _ ↦ typeBMahonian_eq_rec n (k - j)

/-- Row $n = 1$ of the Mahonian triangle of type $B$: `[1, 1]`. -/
theorem table1_row1 :
    (List.range 2).map (fun k ↦ typeBMahonian 1 k) = [1, 1] := by
  simp_rw [typeBMahonian_eq_rec]; decide

/-- Row $n = 2$ of the Mahonian triangle of type $B$: `[1, 2, 2, 2, 1]`. -/
theorem table1_row2 :
    (List.range 5).map (fun k ↦ typeBMahonian 2 k) = [1, 2, 2, 2, 1] := by
  simp_rw [typeBMahonian_eq_rec]; decide

/-- Row $n = 3$ of the Mahonian triangle of type $B$: `[1, 3, 5, 7, 8, 8, 7, 5, 3, 1]`. -/
theorem table1_row3 :
    (List.range 10).map (fun k ↦ typeBMahonian 3 k) = [1, 3, 5, 7, 8, 8, 7, 5, 3, 1] := by
  simp_rw [typeBMahonian_eq_rec]; decide

/-- Row $n = 4$ of the Mahonian triangle of type $B$:
`[1, 4, 9, 16, 24, 32, 39, 44, 46, 44, 39, 32, 24, 16, 9, 4, 1]`. -/
theorem table1_row4 :
    (List.range 17).map (fun k ↦ typeBMahonian 4 k) =
      [1, 4, 9, 16, 24, 32, 39, 44, 46, 44, 39, 32, 24, 16, 9, 4, 1] := by
  simp_rw [typeBMahonian_eq_rec]; decide

end TypeBMahonianAndIdentities

end Papers.arxiv_2408_02424

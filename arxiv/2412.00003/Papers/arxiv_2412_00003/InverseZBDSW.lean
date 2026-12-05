module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import Papers.arxiv_2412_00003.ZSurveyNAndF0
public import Papers.arxiv_2412_00003.CyclicBdswEquiv
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse $Z$-Matrices with the Bi-Diagonal South-West Structure

This module formalizes the characterization of inverse $M$-matrices and inverse $N$-matrices whose
inverses have the bi-diagonal south-west (bdsw) structure, the digraph path-product theorem of
McDonald–Neumann–Schneider–Tsatsomeros, concrete $4 \times 4$ and $5 \times 5$ examples and
parity-sharpness counterexamples, and the circulant cycle-polynomial characterizations for inverse
$M$- and $N$-matrices.

## Main declarations

- `matrixDigraph_eq_nonzeroDigraph`: identification of `matrixDigraph` with `nonzeroDigraph`.
- `isInverseMMatrix_and_isBdsw_inv_iff`: bdsw-inverse characterization of inverse $M$-matrices.
- `isInverseNMatrix_and_isBdsw_inv_iff_of_even`,
  `isInverseNMatrix_and_isBdsw_inv_iff_of_odd`: parity-dependent bdsw-inverse characterizations of
  inverse $N$-matrices.
- `mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff`, `isInverseCyclic_iff_cyclePath_eq`,
  `isInverseMMatrix_and_nonzeroDigraph_inv_iff`: path-product characterization in
  `loopedCycleDigraph n`.
- `example32Matrix`, `example33Matrix`, `example34Matrix`, `remark35Matrix4`, `remark35Matrix5`:
  concrete $4 \times 4$ and $5 \times 5$ examples and parity counterexamples.
- `cyclePermMatrix`, `cyclePolyMatrix`, `isInverseMMatrix_cyclePolyMatrix_iff`,
  `isInverseNMatrix_cyclePolyMatrix_iff`: cycle-permutation polynomial characterizations.

## Source correspondence

Formalizes `main.tex` (lines 209–235 and 544–668):
- Lines 210–219 (Theorem 1.9):
  `mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff`, `isInverseCyclic_iff_cyclePath_eq`,
  `isInverseMMatrix_and_nonzeroDigraph_inv_iff`.
- Lines 221–234 (Theorem 1.10): `cyclePermMatrix`,
  `cyclePolyMatrix`, `isInverseMMatrix_cyclePolyMatrix_iff`.
- Lines 548–564 (Theorem 3.1): `isInverseMMatrix_and_isBdsw_inv_iff`,
  `isInverseNMatrix_and_isBdsw_inv_iff_of_even`, `isInverseNMatrix_and_isBdsw_inv_iff_of_odd`.
- Lines 566–641 (Examples 3.2, 3.3, 3.4, and Remark 3.5): `example32Matrix`, `example33Matrix`,
  `example34Matrix`, `remark35Matrix4`, `remark35Matrix5`, and accompanying lemmas.
- Lines 645–667 (Theorem 3.6): `isInverseNMatrix_cyclePolyMatrix_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix Finset

/-! ### Section 1: Characterization of Inverse $M$- and $N$-Matrices with BDSW Inverses -/

section BdswInverseZ

/-- The nonzero-arc digraph `matrixDigraph A` coincides definitionally with `nonzeroDigraph A`. -/
theorem matrixDigraph_eq_nonzeroDigraph {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    matrixDigraph A = nonzeroDigraph A :=
  rfl

private lemma isInverseNMatrix_iff_isUnit_and_Z_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    IsInverseNMatrix A ↔
      2 ≤ Fintype.card ι ∧ IsUnit A ∧ A⁻¹.IsZMatrix ∧ IsEntrywiseNeg A := by
  constructor
  · rintro ⟨hunit, hN⟩
    have hZ : A⁻¹.IsZMatrix := hN.isZMatrix
    have hJ := (isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZ).mp hN
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    rw [Matrix.nonsing_inv_nonsing_inv A hdet] at hJ
    exact ⟨hJ.1, hunit, hZ, hJ.2.2⟩
  · rintro ⟨hn, hunit, hZ, hneg⟩
    have hunitInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hunit
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    have hinv2 : IsEntrywiseNeg (A⁻¹)⁻¹ := by
      rwa [Matrix.nonsing_inv_nonsing_inv A hdet]
    exact ⟨hunit, (isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZ).mpr ⟨hn, hunitInv, hinv2⟩⟩

private lemma prod_neg_sign_of_isEntrywiseNeg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsEntrywiseNeg A) (s : Finset (Fin n)) :
    (Even s.card → 0 < ∏ k ∈ s, A k k) ∧ (Odd s.card → ∏ k ∈ s, A k k < 0) := by
  have hpos : 0 < ∏ k ∈ s, (-A k k) :=
    Finset.prod_pos fun k _ => neg_pos.mpr (hA k k)
  have hprod : ∏ k ∈ s, A k k = (-1 : ℝ) ^ s.card * ∏ k ∈ s, (-A k k) := by
    calc ∏ k ∈ s, A k k
        = ∏ k ∈ s, (-1 : ℝ) * (-A k k) := Finset.prod_congr rfl fun k _ => by ring
      _ = (∏ _k ∈ s, (-1 : ℝ)) * ∏ k ∈ s, (-A k k) := Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ s.card * ∏ k ∈ s, (-A k k) := by rw [Finset.prod_const]
  rw [hprod]
  constructor
  · intro heven
    rw [heven.neg_one_pow, one_mul]
    exact hpos
  · intro hodd
    rw [hodd.neg_one_pow, neg_one_mul, neg_lt_zero]
    exact hpos

private lemma isEntrywisePos_of_isEntrywiseNonneg_isFullMatrix {m n R : Type*} [PartialOrder R]
    [Zero R] {A : Matrix m n R} (hnn : A.IsEntrywiseNonneg) (hfull : IsFullMatrix A) :
    IsEntrywisePos A :=
  fun i j => lt_of_le_of_ne (hnn.apply i j) (hfull.apply_ne_zero i j).symm

private lemma card_erase_erase {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

private lemma inv_zero_one_formula_and_nonpos {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hunit : IsUnit A) (hZ : A⁻¹.IsZMatrix)
    (hcyc : IsInverseCyclic A) :
    A⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ ≤ 0 ∧
      A⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ =
        -(A ⟨0, by omega⟩ ⟨1, by omega⟩ *
            ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, A k k) /
          (diagProd A - cyclicProd A) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨hZ.offDiag_nonpos hne01, ?_⟩
  rw [inv_eq_cyclicInvMatrix hn hunit hcyc]
  exact cyclicInvMatrix_apply_superdiag A rfl

private lemma isZMatrix_inv_of_cyclicInvMatrix {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hunit : IsUnit A) (hcyc : IsInverseCyclic A)
    (hnonpos : ∀ i j : Fin n, i ≠ j →
      -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) /
        (diagProd A - cyclicProd A) ≤ 0) :
    A⁻¹.IsZMatrix := by
  rw [Matrix.isZMatrix_iff, inv_eq_cyclicInvMatrix hn hunit hcyc]
  intro i j hij
  rw [cyclicInvMatrix_apply]
  split_ifs with hdiag hsup
  · exact absurd hdiag hij
  · exact hnonpos i j hij
  · exact le_rfl

/-- An `n × n` real matrix `A` (`2 ≤ n`) is an inverse $M$-matrix with a bi-diagonal south-west
inverse if and only if `A` is entrywise strictly positive, `0 < diagProd A - cyclicProd A`, and
`A` has the inverse cyclic property. -/
theorem isInverseMMatrix_and_isBdsw_inv_iff {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} :
    (IsInverseMMatrix A ∧ IsBdsw A⁻¹) ↔
      IsEntrywisePos A ∧ 0 < diagProd A - cyclicProd A ∧ IsInverseCyclic A := by
  constructor
  · rintro ⟨hIM, hbdsw⟩
    obtain ⟨hunit, hZ, hnn⟩ := isInverseMMatrix_iff_isUnit_and_Z_nonneg.mp hIM
    obtain ⟨hfull, hcyc⟩ := (isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mpr hbdsw
    have hpos : IsEntrywisePos A := isEntrywisePos_of_isEntrywiseNonneg_isFullMatrix hnn hfull
    have hdc_ne : diagProd A - cyclicProd A ≠ 0 := (hcyc.isUnit_iff hn).mp hunit
    obtain ⟨hinv_le, hinv_eq⟩ := inv_zero_one_formula_and_nonpos hn hunit hZ hcyc
    have hnum_pos :
        0 < A ⟨0, by omega⟩ ⟨1, by omega⟩ *
          ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, A k k :=
      mul_pos (hpos _ _) (Finset.prod_pos fun k _ => hpos k k)
    have hdc_pos : 0 < diagProd A - cyclicProd A := by
      by_contra hle
      push Not at hle
      have hdc_neg : diagProd A - cyclicProd A < 0 := lt_of_le_of_ne hle hdc_ne
      have hdiv_pos : 0 < A⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [hinv_eq]
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hnum_pos) hdc_neg
      linarith
    exact ⟨hpos, hdc_pos, hcyc⟩
  · rintro ⟨hpos, hdc_pos, hcyc⟩
    have hfull : IsFullMatrix A := fun i j => (hpos i j).ne'
    have hunit : IsUnit A := (hcyc.isUnit_iff hn).mpr hdc_pos.ne'
    have hbdsw : IsBdsw A⁻¹ :=
      (isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mp ⟨hfull, hcyc⟩
    have hZ : A⁻¹.IsZMatrix := isZMatrix_inv_of_cyclicInvMatrix hn hunit hcyc fun i j _ => by
      have hnum_pos : 0 < A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k :=
        mul_pos (hpos i j) (Finset.prod_pos fun k _ => hpos k k)
      exact (div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) hdc_pos).le
    exact ⟨isInverseMMatrix_iff_isUnit_and_Z_nonneg.mpr
      ⟨hunit, hZ, hpos.isEntrywiseNonneg⟩, hbdsw⟩

/-- For even order `n`, an `n × n` real matrix `A` is an inverse $N$-matrix with a bi-diagonal
south-west inverse if and only if `A` is entrywise strictly negative, has the inverse cyclic
property, and satisfies `diagProd A - cyclicProd A < 0`. -/
theorem isInverseNMatrix_and_isBdsw_inv_iff_of_even {n : ℕ} (heven : Even n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    (IsInverseNMatrix A ∧ IsBdsw A⁻¹) ↔
      IsEntrywiseNeg A ∧ IsInverseCyclic A ∧ diagProd A - cyclicProd A < 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · rintro ⟨hIN, _⟩
      obtain ⟨h2, _, _, _⟩ := isInverseNMatrix_iff_isUnit_and_Z_neg.mp hIN
      simp at h2
    · rintro ⟨_, _, hdc⟩
      simp at hdc
  · obtain ⟨m, rfl⟩ := heven
    have hn : 2 ≤ m + m := by omega
    constructor
    · rintro ⟨hIN, hbdsw⟩
      obtain ⟨_, hunit, hZ, hneg⟩ := isInverseNMatrix_iff_isUnit_and_Z_neg.mp hIN
      have hcyc : IsInverseCyclic A :=
        ((isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mpr hbdsw).2
      have hdc_ne : diagProd A - cyclicProd A ≠ 0 := (hcyc.isUnit_iff hn).mp hunit
      obtain ⟨hinv_le, hinv_eq⟩ := inv_zero_one_formula_and_nonpos hn hunit hZ hcyc
      have hne01 : (⟨0, by omega⟩ : Fin (m + m)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hcard_even :
          Even ((Finset.univ.erase (⟨0, by omega⟩ : Fin (m + m))).erase ⟨1, by omega⟩).card := by
        rw [card_erase_erase hne01]
        exact ⟨m - 1, by omega⟩
      have hprod_pos :
          0 < ∏ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (m + m))).erase ⟨1, by omega⟩, A k k :=
        (prod_neg_sign_of_isEntrywiseNeg hneg _).1 hcard_even
      have hnum_pos :
          0 < -(A ⟨0, by omega⟩ ⟨1, by omega⟩ *
            ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, A k k) :=
        neg_pos.mpr (mul_neg_of_neg_of_pos (hneg _ _) hprod_pos)
      have hdc_neg : diagProd A - cyclicProd A < 0 := by
        by_contra hge
        push Not at hge
        have hdc_pos : 0 < diagProd A - cyclicProd A := lt_of_le_of_ne hge hdc_ne.symm
        have hdiv_pos : 0 < A⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          rw [hinv_eq]
          exact div_pos hnum_pos hdc_pos
        linarith
      exact ⟨hneg, hcyc, hdc_neg⟩
    · rintro ⟨hneg, hcyc, hdc_neg⟩
      have hfull : IsFullMatrix A := fun i j => (hneg i j).ne
      have hunit : IsUnit A := (hcyc.isUnit_iff hn).mpr hdc_neg.ne
      have hbdsw : IsBdsw A⁻¹ :=
        (isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mp ⟨hfull, hcyc⟩
      have hZ : A⁻¹.IsZMatrix := isZMatrix_inv_of_cyclicInvMatrix hn hunit hcyc fun i j hij => by
        have hcard_even : Even ((Finset.univ.erase i).erase j).card := by
          rw [card_erase_erase hij]
          exact ⟨m - 1, by omega⟩
        have hprod_pos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, A k k :=
          (prod_neg_sign_of_isEntrywiseNeg hneg _).1 hcard_even
        have hnum_pos : 0 < -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) :=
          neg_pos.mpr (mul_neg_of_neg_of_pos (hneg i j) hprod_pos)
        exact (div_neg_of_pos_of_neg hnum_pos hdc_neg).le
      exact ⟨isInverseNMatrix_iff_isUnit_and_Z_neg.mpr
        ⟨by simpa using hn, hunit, hZ, hneg⟩, hbdsw⟩

/-- For odd order `n`, an `n × n` real matrix `A` is an inverse $N$-matrix with a bi-diagonal
south-west inverse if and only if `A` is entrywise strictly negative, has the inverse cyclic
property, and satisfies `0 < diagProd A - cyclicProd A`. -/
theorem isInverseNMatrix_and_isBdsw_inv_iff_of_odd {n : ℕ} (hodd : Odd n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    (IsInverseNMatrix A ∧ IsBdsw A⁻¹) ↔
      IsEntrywiseNeg A ∧ IsInverseCyclic A ∧ 0 < diagProd A - cyclicProd A := by
  by_cases hn1 : n = 1
  · subst hn1
    constructor
    · rintro ⟨hIN, _⟩
      obtain ⟨h2, _, _, _⟩ := isInverseNMatrix_iff_isUnit_and_Z_neg.mp hIN
      simp at h2
    · rintro ⟨_, _, hdc⟩
      simp at hdc
  · obtain ⟨m, rfl⟩ := hodd
    have hn : 3 ≤ 2 * m + 1 := by omega
    have hn2 : 2 ≤ 2 * m + 1 := by omega
    constructor
    · rintro ⟨hIN, hbdsw⟩
      obtain ⟨_, hunit, hZ, hneg⟩ := isInverseNMatrix_iff_isUnit_and_Z_neg.mp hIN
      have hcyc : IsInverseCyclic A :=
        ((isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mpr hbdsw).2
      have hdc_ne : diagProd A - cyclicProd A ≠ 0 := (hcyc.isUnit_iff hn2).mp hunit
      obtain ⟨hinv_le, hinv_eq⟩ := inv_zero_one_formula_and_nonpos hn2 hunit hZ hcyc
      have hne01 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hcard_odd :
          Odd ((Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m + 1))).erase ⟨1, by omega⟩).card := by
        rw [card_erase_erase hne01]
        exact ⟨m - 1, by omega⟩
      have hprod_neg :
          ∏ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m + 1))).erase ⟨1, by omega⟩,
            A k k < 0 :=
        (prod_neg_sign_of_isEntrywiseNeg hneg _).2 hcard_odd
      have hnum_neg :
          -(A ⟨0, by omega⟩ ⟨1, by omega⟩ *
            ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, A k k) < 0 :=
        neg_neg_of_pos (mul_pos_of_neg_of_neg (hneg _ _) hprod_neg)
      have hdc_pos : 0 < diagProd A - cyclicProd A := by
        by_contra hle
        push Not at hle
        have hdc_neg : diagProd A - cyclicProd A < 0 := lt_of_le_of_ne hle hdc_ne
        have hdiv_pos : 0 < A⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          rw [hinv_eq]
          exact div_pos_of_neg_of_neg hnum_neg hdc_neg
        linarith
      exact ⟨hneg, hcyc, hdc_pos⟩
    · rintro ⟨hneg, hcyc, hdc_pos⟩
      have hfull : IsFullMatrix A := fun i j => (hneg i j).ne
      have hunit : IsUnit A := (hcyc.isUnit_iff hn2).mpr hdc_pos.ne'
      have hbdsw : IsBdsw A⁻¹ :=
        (isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv hunit).mp ⟨hfull, hcyc⟩
      have hZ : A⁻¹.IsZMatrix := isZMatrix_inv_of_cyclicInvMatrix hn2 hunit hcyc fun i j hij => by
        have hcard_odd : Odd ((Finset.univ.erase i).erase j).card := by
          rw [card_erase_erase hij]
          exact ⟨m - 1, by omega⟩
        have hprod_neg : ∏ k ∈ (Finset.univ.erase i).erase j, A k k < 0 :=
          (prod_neg_sign_of_isEntrywiseNeg hneg _).2 hcard_odd
        have hnum_neg : -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) < 0 :=
          neg_neg_of_pos (mul_pos_of_neg_of_neg (hneg i j) hprod_neg)
        exact (div_neg_of_neg_of_pos hnum_neg hdc_pos).le
      exact ⟨isInverseNMatrix_iff_isUnit_and_Z_neg.mpr
        ⟨by simpa using hn2, hunit, hZ, hneg⟩, hbdsw⟩

end BdswInverseZ

/-! ### Section 2: Path-Product Characterization in `loopedCycleDigraph n` -/

section CyclePathCharacterization

private lemma path_mem_getLast_of_head_eq_last {V : Type*} :
    ∀ {P : List V} {u v : V}, P ≠ [] → P.Nodup → P.head? = some u → P.getLast? = some v →
      u = v → P = [u]
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | [x], u, _, _, _, hu, _, _ => by
    have hx : x = u := Option.some.inj hu
    subst hx
    rfl
  | a :: b :: rest, u, v, _, hnd, hu, hv, huv => by
    have ha : a = u := Option.some.inj hu
    subst ha
    have hlast : (b :: rest).getLast (List.cons_ne_nil b rest) = v := by
      simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast] using hv
    have hmem : a ∈ b :: rest := by
      rw [huv, ← hlast]
      exact List.getLast_mem (List.cons_ne_nil b rest)
    exact absurd hmem (List.nodup_cons.mp hnd).1

/-- Along the unique directed path `P` from `i` to `j` (`i ≠ j`) in `loopedCycleDigraph n`, an
interior vertex `k` (`k ≠ i`, `k ≠ j`) lies on `P` if and only if `k` lies strictly between `i`
and `j` in the cyclic order `0 → 1 → ⋯ → n - 1 → 0`. -/
theorem mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∀ {P : List (Fin n)}, (loopedCycleDigraph n).IsDirectedPathFromTo P i j →
      (k ∈ P ↔ (i < j ∧ i < k ∧ k < j) ∨ (j < i ∧ (i < k ∨ k < j)))
  | [], hP => absurd rfl hP.1.ne_nil
  | [x], hP => by
    have hxi : x = i := Option.some.inj hP.2.1
    have hxj : x = j := Option.some.inj hP.2.2
    exact absurd (hxi.symm.trans hxj) hij
  | x :: y :: rest, hP => by
    have hxi : x = i := Option.some.inj hP.2.1
    subst x
    have hnd := hP.1.nodup
    have hchain := hP.1.isChain
    have hiy : i ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hadj : (loopedCycleDigraph n).Adj i y := (List.isChain_cons_cons.mp hchain).1
    have hyval : (y : ℕ) = ((i : ℕ) + 1) % n :=
      ((loopedCycleDigraph_adj_iff_mod n i y).mp hadj).resolve_left hiy
    have htail : (loopedCycleDigraph n).IsDirectedPathFromTo (y :: rest) y j := by
      refine ⟨⟨List.cons_ne_nil _ _, hnd.of_cons, (List.isChain_cons_cons.mp hchain).2⟩,
        rfl, ?_⟩
      simpa [List.getLast?_cons_cons] using hP.2.2
    constructor
    · intro hkP
      have hk_tail : k ∈ y :: rest :=
        (List.mem_cons.mp hkP).resolve_left hki
      by_cases hyj : y = j
      · have hsing := path_mem_getLast_of_head_eq_last (List.cons_ne_nil _ _) hnd.of_cons rfl
          htail.2.2 hyj
        rw [hsing, hyj] at hk_tail
        exact absurd (List.mem_singleton.mp hk_tail) hkj
      · by_cases hky : k = y
        · subst k
          by_cases hlast : (i : ℕ) + 1 = n
          · have hy0 : (y : ℕ) = 0 := by rw [hyval, hlast, Nat.mod_self]
            have hlt_ji : j < i := Fin.lt_def.2 (by
              have hj_lt : (j : ℕ) < n := j.isLt
              have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
              omega)
            have hlt_yj : y < j := Fin.lt_def.2 (by
              have hne : (j : ℕ) ≠ (y : ℕ) := fun h => hyj (Fin.ext h.symm)
              omega)
            exact .inr ⟨hlt_ji, .inr hlt_yj⟩
          · have hilt : (i : ℕ) + 1 < n := by omega
            have hy1 : (y : ℕ) = (i : ℕ) + 1 := by
              rw [hyval, Nat.mod_eq_of_lt hilt]
            have hiy_lt : i < y := Fin.lt_def.2 (by omega)
            rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
            · have hyj_lt : y < j := Fin.lt_def.2 (by
                have hne : (y : ℕ) ≠ (j : ℕ) := fun h => hyj (Fin.ext h)
                have h1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 hij_lt
                omega)
              exact .inl ⟨hij_lt, hiy_lt, hyj_lt⟩
            · exact .inr ⟨hji_lt, .inl hiy_lt⟩
        · have ih := (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff hyj hky hkj htail).mp
            hk_tail
          by_cases hlast : (i : ℕ) + 1 = n
          · have hy0 : (y : ℕ) = 0 := by rw [hyval, hlast, Nat.mod_self]
            have hji_lt : j < i := Fin.lt_def.2 (by
              have hj_lt : (j : ℕ) < n := j.isLt
              have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
              omega)
            rcases ih with ⟨_, _, hkj_lt⟩ | ⟨hjy_lt, _⟩
            · exact .inr ⟨hji_lt, .inr hkj_lt⟩
            · exfalso
              have h1 : (j : ℕ) < (y : ℕ) := Fin.lt_def.1 hjy_lt
              omega
          · have hilt : (i : ℕ) + 1 < n := by omega
            have hy1 : (y : ℕ) = (i : ℕ) + 1 := by
              rw [hyval, Nat.mod_eq_of_lt hilt]
            rcases ih with ⟨hyj_lt, hyk_lt, hkj_lt⟩ | ⟨hjy_lt, hky_or⟩
            · have hij_lt : i < j := Fin.lt_def.2 (by
                have h1 : (y : ℕ) < (j : ℕ) := Fin.lt_def.1 hyj_lt
                omega)
              have hik_lt : i < k := Fin.lt_def.2 (by
                have h1 : (y : ℕ) < (k : ℕ) := Fin.lt_def.1 hyk_lt
                omega)
              exact .inl ⟨hij_lt, hik_lt, hkj_lt⟩
            · have hji_lt : j < i := Fin.lt_def.2 (by
                have h1 : (j : ℕ) < (y : ℕ) := Fin.lt_def.1 hjy_lt
                have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
                omega)
              refine .inr ⟨hji_lt, ?_⟩
              rcases hky_or with hyk_lt | hkj_lt
              · left; exact Fin.lt_def.2 (by
                  have h1 : (y : ℕ) < (k : ℕ) := Fin.lt_def.1 hyk_lt
                  omega)
              · right; exact hkj_lt
    · intro hk_cond
      right
      by_cases hky : k = y
      · subst k
        exact List.mem_cons_self ..
      · have hyj : y ≠ j := by
          intro heq
          subst y
          by_cases hlast : (i : ℕ) + 1 = n
          · have hj0 : (j : ℕ) = 0 := by rw [hyval, hlast, Nat.mod_self]
            rcases hk_cond with ⟨hij_lt, _, _⟩ | ⟨_, hik_lt | hkj_lt⟩
            · have h1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 hij_lt
              omega
            · have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik_lt
              have hk_lt : (k : ℕ) < n := k.isLt
              omega
            · have h1 : (k : ℕ) < (j : ℕ) := Fin.lt_def.1 hkj_lt
              omega
          · have hilt : (i : ℕ) + 1 < n := by omega
            have hj1 : (j : ℕ) = (i : ℕ) + 1 := by
              rw [hyval, Nat.mod_eq_of_lt hilt]
            rcases hk_cond with ⟨_, hik_lt, hkj_lt⟩ | ⟨hji_lt, _⟩
            · have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik_lt
              have h2 : (k : ℕ) < (j : ℕ) := Fin.lt_def.1 hkj_lt
              omega
            · have h1 : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji_lt
              omega
        refine (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff hyj hky hkj htail).mpr ?_
        by_cases hlast : (i : ℕ) + 1 = n
        · have hy0 : (y : ℕ) = 0 := by rw [hyval, hlast, Nat.mod_self]
          rcases hk_cond with ⟨hij_lt, _, _⟩ | ⟨_, hik_lt | hkj_lt⟩
          · exfalso
            have h1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 hij_lt
            have hj_lt : (j : ℕ) < n := j.isLt
            omega
          · exfalso
            have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik_lt
            have hk_lt : (k : ℕ) < n := k.isLt
            omega
          · have hyj_lt : y < j := Fin.lt_def.2 (by
              have hne : (y : ℕ) ≠ (j : ℕ) := fun h => hyj (Fin.ext h)
              omega)
            have hyk_lt : y < k := Fin.lt_def.2 (by
              have hne : (k : ℕ) ≠ (y : ℕ) := fun h => hky (Fin.ext h)
              omega)
            exact .inl ⟨hyj_lt, hyk_lt, hkj_lt⟩
        · have hilt : (i : ℕ) + 1 < n := by omega
          have hy1 : (y : ℕ) = (i : ℕ) + 1 := by
            rw [hyval, Nat.mod_eq_of_lt hilt]
          rcases hk_cond with ⟨hij_lt, hik_lt, hkj_lt⟩ | ⟨hji_lt, hik_lt | hkj_lt⟩
          · have hyj_lt : y < j := Fin.lt_def.2 (by
              have h1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 hij_lt
              have hne : (y : ℕ) ≠ (j : ℕ) := fun h => hyj (Fin.ext h)
              omega)
            have hyk_lt : y < k := Fin.lt_def.2 (by
              have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik_lt
              have hne : (k : ℕ) ≠ (y : ℕ) := fun h => hky (Fin.ext h)
              omega)
            exact .inl ⟨hyj_lt, hyk_lt, hkj_lt⟩
          · have hjy_lt : j < y := Fin.lt_def.2 (by
              have h1 : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji_lt
              omega)
            have hyk_lt : y < k := Fin.lt_def.2 (by
              have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik_lt
              have hne : (k : ℕ) ≠ (y : ℕ) := fun h => hky (Fin.ext h)
              omega)
            exact .inr ⟨hjy_lt, .inl hyk_lt⟩
          · have hjy_lt : j < y := Fin.lt_def.2 (by
              have h1 : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji_lt
              omega)
            exact .inr ⟨hjy_lt, .inr hkj_lt⟩

/-- Provided all diagonal entries of `A` are nonzero, `A` has the inverse cyclic property if and
only if `A i j = A i k * A k j / A k k` whenever `k` is an interior vertex of the unique directed
path from `i` to `j` in `loopedCycleDigraph n`. -/
theorem isInverseCyclic_iff_cyclePath_eq {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    IsInverseCyclic A ↔
      ∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → ∀ P : List (Fin n),
        (loopedCycleDigraph n).IsDirectedPathFromTo P i j → k ∈ P →
          A i j = A i k * A k j / A k k := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, by omega⟩
  have hlast_mid : ∀ {k j : Fin n}, k < j → j < last →
      IsInverseCyclic A → A last j = A last k * A k j / A k k := by
    intro k j hkj hj_last hA
    have hlast_eq : (last : ℕ) + 1 = n := by dsimp [last]; omega
    have h1 := hA.last_row_eq hj_last hlast_eq
    by_cases hk0 : (k : ℕ) = 0
    · have hk_eq : k = zero := Fin.ext hk0
      rwa [hk_eq]
    · have h0k : zero < k := Fin.lt_def.2 (by dsimp [zero]; omega)
      have h2 := hA.last_row_eq (lt_trans hkj hj_last) hlast_eq
      have h3 := hA.upper_eq h0k hkj
      change A last j = A last zero * A zero j / A zero zero at h1
      change A last k = A last zero * A zero k / A zero zero at h2
      have hd0 : A zero zero ≠ 0 := hdiag zero
      have hdk : A k k ≠ 0 := hdiag k
      rw [h1, h2, h3]
      field_simp
  constructor
  · intro hA i j k hij hki hkj P hP hkP
    have hcond :=
      (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff hij hki hkj hP).mp hkP
    rcases hcond with ⟨_, hik, hkj_lt⟩ | ⟨hji, hik | hkj_lt⟩
    · exact hA.upper_eq hik hkj_lt
    · have hilt : (i : ℕ) + 1 < n := by
        have hk_lt : (k : ℕ) < n := k.isLt
        have h1 : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik
        omega
      by_cases hk_last : k = last
      · rw [hk_last]
        exact hA.lower_ne_last_eq hji hilt
      · have hk_lt_last : k < last := by
          have hk_lt : (k : ℕ) < n := k.isLt
          have hne : (k : ℕ) ≠ n - 1 := fun h => hk_last (Fin.ext h)
          exact Fin.lt_def.2 (by dsimp [last]; omega)
        have hk_lt_n : (k : ℕ) + 1 < n := by
          have h1 : (k : ℕ) < (last : ℕ) := Fin.lt_def.1 hk_lt_last
          dsimp [last] at h1; omega
        have h1 := hA.lower_ne_last_eq hji hilt
        have h2 := hA.lower_ne_last_eq (lt_trans hji hik) hk_lt_n
        have h3 := hA.upper_eq hik hk_lt_last
        change A i j = A i last * A last j / A last last at h1
        change A k j = A k last * A last j / A last last at h2
        have hdk : A k k ≠ 0 := hdiag k
        have hdl : A last last ≠ 0 := hdiag last
        rw [h1, h2, h3]
        field_simp
    · by_cases hi_last : i = last
      · rw [hi_last]
        exact hlast_mid hkj_lt (hi_last ▸ hji) hA
      · have hilt : (i : ℕ) + 1 < n := by
          have hi_lt : (i : ℕ) < n := i.isLt
          have hne : (i : ℕ) ≠ n - 1 := fun h => hi_last (Fin.ext h)
          omega
        have hi_lt_last : i < last := Fin.lt_def.2 (by dsimp [last]; omega)
        have h1 := hA.lower_ne_last_eq hji hilt
        have h2 := hA.lower_ne_last_eq (lt_trans hkj_lt hji) hilt
        have h3 := hlast_mid hkj_lt (lt_trans hji hi_lt_last) hA
        change A i j = A i last * A last j / A last last at h1
        change A i k = A i last * A last k / A last last at h2
        have hdk : A k k ≠ 0 := hdiag k
        have hdl : A last last ≠ 0 := hdiag last
        rw [h1, h2, h3]
        field_simp
  · intro hpath
    rw [isInverseCyclic_iff]
    refine ⟨hdiag, ?_, ?_, ?_⟩
    · intro i k j hik hkj
      obtain ⟨P, hP, _⟩ := existsUnique_directedPathFromTo_loopedCycleDigraph i j
      have hkP : k ∈ P := (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff
        (lt_trans hik hkj).ne hik.ne' hkj.ne hP).mpr (.inl ⟨lt_trans hik hkj, hik, hkj⟩)
      exact hpath i j k (lt_trans hik hkj).ne hik.ne' hkj.ne P hP hkP
    · intro i j hji _
      have hi_lt_last : i < last := Fin.lt_def.2 (by dsimp [last]; omega)
      obtain ⟨P, hP, _⟩ := existsUnique_directedPathFromTo_loopedCycleDigraph i j
      have hlastP : last ∈ P := (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff
        hji.ne' hi_lt_last.ne' (lt_trans hji hi_lt_last).ne' hP).mpr (.inr ⟨hji, .inl hi_lt_last⟩)
      exact hpath i j last hji.ne' hi_lt_last.ne' (lt_trans hji hi_lt_last).ne' P hP hlastP
    · intro i j hji _
      by_cases hj0 : (j : ℕ) = 0
      · have hjeq : j = zero := Fin.ext hj0
        rw [hjeq, mul_div_cancel_right₀ _ (hdiag zero)]
      · have h0j : zero < j := Fin.lt_def.2 (by dsimp [zero]; omega)
        obtain ⟨P, hP, _⟩ := existsUnique_directedPathFromTo_loopedCycleDigraph i j
        have h0P : zero ∈ P := (mem_of_isDirectedPathFromTo_loopedCycleDigraph_iff
          hji.ne' (lt_trans h0j hji).ne h0j.ne hP).mpr (.inr ⟨hji, .inr h0j⟩)
        exact hpath i j zero hji.ne' (lt_trans h0j hji).ne h0j.ne P hP h0P

/-- Characterization of inverse $M$-matrices `A` whose inverse has nonzero digraph
`loopedCycleDigraph n`: `A` is entrywise positive, `cyclicProd A < diagProd A`, and every entry
`A i j` factors as `A i k * A k j / A k k` through each interior vertex `k` of the unique
directed path from `i` to `j` in `loopedCycleDigraph n`. -/
theorem isInverseMMatrix_and_nonzeroDigraph_inv_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} :
    (IsInverseMMatrix A ∧ nonzeroDigraph A⁻¹ = loopedCycleDigraph n) ↔
      IsEntrywisePos A ∧ cyclicProd A < diagProd A ∧
        (∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → ∀ P : List (Fin n),
          (loopedCycleDigraph n).IsDirectedPathFromTo P i j → k ∈ P →
            A i j = A i k * A k j / A k k) := by
  rw [← matrixDigraph_eq_nonzeroDigraph, matrixDigraph_eq_loopedCycleDigraph_iff,
    isInverseMMatrix_and_isBdsw_inv_iff hn]
  constructor
  · rintro ⟨hpos, hdc, hcyc⟩
    have hdiag : ∀ i : Fin n, A i i ≠ 0 := fun i => (hpos i i).ne'
    exact ⟨hpos, sub_pos.mp hdc, (isInverseCyclic_iff_cyclePath_eq hn hdiag).mp hcyc⟩
  · rintro ⟨hpos, hlt, hpath⟩
    have hdiag : ∀ i : Fin n, A i i ≠ 0 := fun i => (hpos i i).ne'
    exact ⟨hpos, sub_pos.mpr hlt, (isInverseCyclic_iff_cyclePath_eq hn hdiag).mpr hpath⟩

end CyclePathCharacterization

/-! ### Section 3: Concrete Examples and Parity-Sharpness Counterexamples -/

section ExamplesAndRemarks

private lemma isUnit_of_mul_eq_one_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr fun h0 => by
      have hd := congrArg Matrix.det h
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
      exact one_ne_zero hd.symm)

/-- Explicit $5 \times 5$ entrywise positive inverse $M$-matrix whose inverse has the bi-diagonal
south-west structure. -/
def example32Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![4, 4, 8, 4, 4], ![1, 2, 4, 2, 2], ![1, 1, 4, 2, 2], ![2, 2, 4, 4, 4],
    ![2, 2, 4, 2, 4]]

/-- Definitional expansion of `example32Matrix`. -/
theorem example32Matrix_def :
    example32Matrix = Matrix.of ![![4, 4, 8, 4, 4], ![1, 2, 4, 2, 2], ![1, 1, 4, 2, 2],
      ![2, 2, 4, 4, 4], ![2, 2, 4, 2, 4]] :=
  rfl

/-- Explicit inverse of `example32Matrix`, which is a bi-diagonal south-west $M$-matrix. -/
noncomputable def example32MatrixInv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • Matrix.of ![![2, -4, 0, 0, 0], ![0, 4, -4, 0, 0], ![0, 0, 2, -1, 0],
    ![0, 0, 0, 2, -2], ![-1, 0, 0, 0, 2]]

/-- Definitional expansion of `example32MatrixInv`. -/
theorem example32MatrixInv_def :
    example32MatrixInv = (1 / 4 : ℝ) • Matrix.of ![![2, -4, 0, 0, 0], ![0, 4, -4, 0, 0],
      ![0, 0, 2, -1, 0], ![0, 0, 0, 2, -2], ![-1, 0, 0, 0, 2]] :=
  rfl

private lemma example32Matrix_mul_inv : example32Matrix * example32MatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, example32Matrix, example32MatrixInv] <;>
    norm_num

/-- `example32Matrix` is invertible. -/
theorem isUnit_example32Matrix : IsUnit example32Matrix :=
  isUnit_of_mul_eq_one_right example32Matrix_mul_inv

/-- `example32Matrix⁻¹ = example32MatrixInv`. -/
theorem example32Matrix_inv_eq : example32Matrix⁻¹ = example32MatrixInv :=
  Matrix.inv_eq_right_inv example32Matrix_mul_inv

/-- `example32Matrix` is entrywise strictly positive. -/
theorem isEntrywisePos_example32Matrix : IsEntrywisePos example32Matrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [example32Matrix]

/-- `example32Matrix⁻¹` is a bi-diagonal south-west matrix. -/
theorem isBdsw_example32Matrix_inv : IsBdsw example32Matrix⁻¹ := by
  rw [example32Matrix_inv_eq, isBdsw_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example32MatrixInv]

/-- `example32Matrix` is an inverse $M$-matrix. -/
theorem isInverseMMatrix_example32Matrix : IsInverseMMatrix example32Matrix := by
  rw [isInverseMMatrix_iff_isUnit_and_Z_nonneg]
  refine ⟨isUnit_example32Matrix, ?_, isEntrywisePos_example32Matrix.isEntrywiseNonneg⟩
  rw [example32Matrix_inv_eq, Matrix.isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example32MatrixInv]

/-- `example32Matrix` has the inverse cyclic property. -/
theorem isInverseCyclic_example32Matrix : IsInverseCyclic example32Matrix :=
  ((isInverseMMatrix_and_isBdsw_inv_iff (by decide)).mp
    ⟨isInverseMMatrix_example32Matrix, isBdsw_example32Matrix_inv⟩).2.2

/-- Explicit $4 \times 4$ even-order entrywise negative inverse $N$-matrix whose inverse has the
bi-diagonal south-west structure. -/
def example33Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-2, -2, -4, -8], ![-4, -1, -2, -4], ![-2, -2, -1, -2], ![-2, -2, -4, -2]]

/-- Definitional expansion of `example33Matrix`. -/
theorem example33Matrix_def :
    example33Matrix = Matrix.of ![![-2, -2, -4, -8], ![-4, -1, -2, -4], ![-2, -2, -1, -2],
      ![-2, -2, -4, -2]] :=
  rfl

/-- Explicit inverse of `example33Matrix`, which is a bi-diagonal south-west $N$-matrix. -/
noncomputable def example33MatrixInv : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 6 : ℝ) • Matrix.of ![![1, -2, 0, 0], ![0, 2, -4, 0], ![0, 0, 2, -2], ![-1, 0, 0, 1]]

/-- Definitional expansion of `example33MatrixInv`. -/
theorem example33MatrixInv_def :
    example33MatrixInv = (1 / 6 : ℝ) • Matrix.of ![![1, -2, 0, 0], ![0, 2, -4, 0],
      ![0, 0, 2, -2], ![-1, 0, 0, 1]] :=
  rfl

private lemma example33Matrix_mul_inv : example33Matrix * example33MatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, example33Matrix, example33MatrixInv] <;>
    norm_num

/-- `example33Matrix` is invertible. -/
theorem isUnit_example33Matrix : IsUnit example33Matrix :=
  isUnit_of_mul_eq_one_right example33Matrix_mul_inv

/-- `example33Matrix⁻¹ = example33MatrixInv`. -/
theorem example33Matrix_inv_eq : example33Matrix⁻¹ = example33MatrixInv :=
  Matrix.inv_eq_right_inv example33Matrix_mul_inv

/-- `example33Matrix` is entrywise strictly negative. -/
theorem isEntrywiseNeg_example33Matrix : IsEntrywiseNeg example33Matrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [example33Matrix]

/-- `example33Matrix⁻¹` is a bi-diagonal south-west matrix. -/
theorem isBdsw_example33Matrix_inv : IsBdsw example33Matrix⁻¹ := by
  rw [example33Matrix_inv_eq, isBdsw_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example33MatrixInv]

/-- `example33Matrix` is an inverse $N$-matrix. -/
theorem isInverseNMatrix_example33Matrix : IsInverseNMatrix example33Matrix := by
  rw [isInverseNMatrix_iff_isUnit_and_Z_neg]
  refine ⟨by decide, isUnit_example33Matrix, ?_, isEntrywiseNeg_example33Matrix⟩
  rw [example33Matrix_inv_eq, Matrix.isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example33MatrixInv]

/-- `example33Matrix` has the inverse cyclic property. -/
theorem isInverseCyclic_example33Matrix : IsInverseCyclic example33Matrix :=
  ((isInverseNMatrix_and_isBdsw_inv_iff_of_even (by decide)).mp
    ⟨isInverseNMatrix_example33Matrix, isBdsw_example33Matrix_inv⟩).2.1

/-- Explicit $5 \times 5$ odd-order entrywise negative inverse $N$-matrix whose inverse has the
bi-diagonal south-west structure. -/
def example34Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![-2, -2, -4, -8, -16], ![-8, -1, -2, -4, -8], ![-4, -4, -1, -2, -4],
    ![-2, -2, -4, -1, -2], ![-2, -2, -4, -8, -2]]

/-- Definitional expansion of `example34Matrix`. -/
theorem example34Matrix_def :
    example34Matrix = Matrix.of ![![-2, -2, -4, -8, -16], ![-8, -1, -2, -4, -8],
      ![-4, -4, -1, -2, -4], ![-2, -2, -4, -1, -2], ![-2, -2, -4, -8, -2]] :=
  rfl

/-- Explicit inverse of `example34Matrix`, which is a bi-diagonal south-west $N$-matrix. -/
noncomputable def example34MatrixInv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 14 : ℝ) • Matrix.of ![![1, -2, 0, 0, 0], ![0, 2, -4, 0, 0], ![0, 0, 2, -4, 0],
    ![0, 0, 0, 2, -2], ![-1, 0, 0, 0, 1]]

/-- Definitional expansion of `example34MatrixInv`. -/
theorem example34MatrixInv_def :
    example34MatrixInv = (1 / 14 : ℝ) • Matrix.of ![![1, -2, 0, 0, 0], ![0, 2, -4, 0, 0],
      ![0, 0, 2, -4, 0], ![0, 0, 0, 2, -2], ![-1, 0, 0, 0, 1]] :=
  rfl

private lemma example34Matrix_mul_inv : example34Matrix * example34MatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, example34Matrix, example34MatrixInv] <;>
    norm_num

/-- `example34Matrix` is invertible. -/
theorem isUnit_example34Matrix : IsUnit example34Matrix :=
  isUnit_of_mul_eq_one_right example34Matrix_mul_inv

/-- `example34Matrix⁻¹ = example34MatrixInv`. -/
theorem example34Matrix_inv_eq : example34Matrix⁻¹ = example34MatrixInv :=
  Matrix.inv_eq_right_inv example34Matrix_mul_inv

/-- `example34Matrix` is entrywise strictly negative. -/
theorem isEntrywiseNeg_example34Matrix : IsEntrywiseNeg example34Matrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [example34Matrix]

/-- `example34Matrix⁻¹` is a bi-diagonal south-west matrix. -/
theorem isBdsw_example34Matrix_inv : IsBdsw example34Matrix⁻¹ := by
  rw [example34Matrix_inv_eq, isBdsw_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example34MatrixInv]

/-- `example34Matrix` is an inverse $N$-matrix. -/
theorem isInverseNMatrix_example34Matrix : IsInverseNMatrix example34Matrix := by
  rw [isInverseNMatrix_iff_isUnit_and_Z_neg]
  refine ⟨by decide, isUnit_example34Matrix, ?_, isEntrywiseNeg_example34Matrix⟩
  rw [example34Matrix_inv_eq, Matrix.isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example34MatrixInv]

/-- `example34Matrix` has the inverse cyclic property. -/
theorem isInverseCyclic_example34Matrix : IsInverseCyclic example34Matrix :=
  ((isInverseNMatrix_and_isBdsw_inv_iff_of_odd (by decide)).mp
    ⟨isInverseNMatrix_example34Matrix, isBdsw_example34Matrix_inv⟩).2.1

/-- Explicit $4 \times 4$ even-order entrywise negative inverse cyclic matrix with
`0 < diagProd - cyclicProd`, showing parity sharpness when the sign of `d - c` is reversed. -/
def remark35Matrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-2, -2, -2, -2], ![-1, -2, -2, -2], ![-1, -1, -2, -2], ![-1, -1, -1, -2]]

/-- Definitional expansion of `remark35Matrix4`. -/
theorem remark35Matrix4_def :
    remark35Matrix4 = Matrix.of ![![-2, -2, -2, -2], ![-1, -2, -2, -2], ![-1, -1, -2, -2],
      ![-1, -1, -1, -2]] :=
  rfl

/-- Explicit inverse of `remark35Matrix4`. -/
noncomputable def remark35Matrix4Inv : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![-2, 2, 0, 0], ![0, -2, 2, 0], ![0, 0, -2, 2], ![1, 0, 0, -2]]

/-- Definitional expansion of `remark35Matrix4Inv`. -/
theorem remark35Matrix4Inv_def :
    remark35Matrix4Inv = (1 / 2 : ℝ) • Matrix.of ![![-2, 2, 0, 0], ![0, -2, 2, 0],
      ![0, 0, -2, 2], ![1, 0, 0, -2]] :=
  rfl

private lemma remark35Matrix4_mul_inv : remark35Matrix4 * remark35Matrix4Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, remark35Matrix4, remark35Matrix4Inv] <;>
    norm_num

/-- `remark35Matrix4` is invertible. -/
theorem isUnit_remark35Matrix4 : IsUnit remark35Matrix4 :=
  isUnit_of_mul_eq_one_right remark35Matrix4_mul_inv

/-- `remark35Matrix4⁻¹ = remark35Matrix4Inv`. -/
theorem remark35Matrix4_inv_eq : remark35Matrix4⁻¹ = remark35Matrix4Inv :=
  Matrix.inv_eq_right_inv remark35Matrix4_mul_inv

/-- `remark35Matrix4` is entrywise strictly negative. -/
theorem isEntrywiseNeg_remark35Matrix4 : IsEntrywiseNeg remark35Matrix4 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [remark35Matrix4]

/-- `remark35Matrix4⁻¹` is a bi-diagonal south-west matrix. -/
theorem isBdsw_remark35Matrix4_inv : IsBdsw remark35Matrix4⁻¹ := by
  rw [remark35Matrix4_inv_eq, isBdsw_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [remark35Matrix4Inv]

/-- `remark35Matrix4` has the inverse cyclic property. -/
theorem isInverseCyclic_remark35Matrix4 : IsInverseCyclic remark35Matrix4 :=
  ((isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv isUnit_remark35Matrix4).mpr
    isBdsw_remark35Matrix4_inv).2

/-- For `remark35Matrix4`, `0 < diagProd remark35Matrix4 - cyclicProd remark35Matrix4`. -/
theorem diagProd_sub_cyclicProd_pos_remark35Matrix4 :
    0 < diagProd remark35Matrix4 - cyclicProd remark35Matrix4 := by
  rw [diagProd_def, Fin.prod_univ_four, cyclicProd_eq_prod_mul (by decide), Fin.prod_univ_three]
  norm_num [remark35Matrix4]

/-- `remark35Matrix4⁻¹` is not an $N$-matrix (its `(0, 1)` entry is strictly positive). -/
theorem not_isNMatrix_remark35Matrix4_inv : ¬ IsNMatrix remark35Matrix4⁻¹ := by
  intro hN
  have hle : remark35Matrix4⁻¹ 0 1 ≤ 0 := hN.isZMatrix.offDiag_nonpos (by decide)
  rw [remark35Matrix4_inv_eq] at hle
  norm_num [remark35Matrix4Inv] at hle

/-- Explicit $5 \times 5$ odd-order entrywise negative inverse cyclic matrix with
`diagProd - cyclicProd < 0`, showing parity sharpness when the sign of `d - c` is reversed. -/
def remark35Matrix5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![-2, -2, -2, -2, -2], ![-1, -2, -2, -2, -2], ![-1, -1, -2, -2, -2],
    ![-1, -1, -1, -2, -2], ![-1, -1, -1, -1, -2]]

/-- Definitional expansion of `remark35Matrix5`. -/
theorem remark35Matrix5_def :
    remark35Matrix5 = Matrix.of ![![-2, -2, -2, -2, -2], ![-1, -2, -2, -2, -2],
      ![-1, -1, -2, -2, -2], ![-1, -1, -1, -2, -2], ![-1, -1, -1, -1, -2]] :=
  rfl

/-- Explicit inverse of `remark35Matrix5`. -/
noncomputable def remark35Matrix5Inv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![-2, 2, 0, 0, 0], ![0, -2, 2, 0, 0], ![0, 0, -2, 2, 0],
    ![0, 0, 0, -2, 2], ![1, 0, 0, 0, -2]]

/-- Definitional expansion of `remark35Matrix5Inv`. -/
theorem remark35Matrix5Inv_def :
    remark35Matrix5Inv = (1 / 2 : ℝ) • Matrix.of ![![-2, 2, 0, 0, 0], ![0, -2, 2, 0, 0],
      ![0, 0, -2, 2, 0], ![0, 0, 0, -2, 2], ![1, 0, 0, 0, -2]] :=
  rfl

private lemma remark35Matrix5_mul_inv : remark35Matrix5 * remark35Matrix5Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, remark35Matrix5, remark35Matrix5Inv] <;>
    norm_num

/-- `remark35Matrix5` is invertible. -/
theorem isUnit_remark35Matrix5 : IsUnit remark35Matrix5 :=
  isUnit_of_mul_eq_one_right remark35Matrix5_mul_inv

/-- `remark35Matrix5⁻¹ = remark35Matrix5Inv`. -/
theorem remark35Matrix5_inv_eq : remark35Matrix5⁻¹ = remark35Matrix5Inv :=
  Matrix.inv_eq_right_inv remark35Matrix5_mul_inv

/-- `remark35Matrix5` is entrywise strictly negative. -/
theorem isEntrywiseNeg_remark35Matrix5 : IsEntrywiseNeg remark35Matrix5 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [remark35Matrix5]

/-- `remark35Matrix5⁻¹` is a bi-diagonal south-west matrix. -/
theorem isBdsw_remark35Matrix5_inv : IsBdsw remark35Matrix5⁻¹ := by
  rw [remark35Matrix5_inv_eq, isBdsw_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [remark35Matrix5Inv]

/-- `remark35Matrix5` has the inverse cyclic property. -/
theorem isInverseCyclic_remark35Matrix5 : IsInverseCyclic remark35Matrix5 :=
  ((isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv isUnit_remark35Matrix5).mpr
    isBdsw_remark35Matrix5_inv).2

/-- For `remark35Matrix5`, `diagProd remark35Matrix5 - cyclicProd remark35Matrix5 < 0`. -/
theorem diagProd_sub_cyclicProd_neg_remark35Matrix5 :
    diagProd remark35Matrix5 - cyclicProd remark35Matrix5 < 0 := by
  rw [diagProd_def, Fin.prod_univ_five, cyclicProd_eq_prod_mul (by decide), Fin.prod_univ_four]
  norm_num [remark35Matrix5]

/-- `remark35Matrix5⁻¹` is not a Z-matrix (its `(0, 1)` entry is `1 > 0`). -/
theorem not_isZMatrix_remark35Matrix5_inv : ¬ remark35Matrix5⁻¹.IsZMatrix := by
  intro hZ
  have hle : remark35Matrix5⁻¹ 0 1 ≤ 0 := hZ.offDiag_nonpos (by decide)
  rw [remark35Matrix5_inv_eq] at hle
  norm_num [remark35Matrix5Inv] at hle

/-- `remark35Matrix5⁻¹` is not an $N$-matrix. -/
theorem not_isNMatrix_remark35Matrix5_inv : ¬ IsNMatrix remark35Matrix5⁻¹ :=
  fun hN => not_isZMatrix_remark35Matrix5_inv hN.isZMatrix

end ExamplesAndRemarks

/-! ### Section 4: Cycle-Permutation Polynomials for Inverse $M$- and $N$-Matrices -/

section CyclePolynomial

/-- The `n × n` cyclic permutation matrix whose `(i, j)` entry is `1` when
`(j : ℕ) = ((i : ℕ) + 1) % n` and `0` otherwise, with columns `(e^{n-1}, e^0, …, e^{n-2})` for
`1 ≤ n`. -/
def cyclePermMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) => if (j : ℕ) = ((i : ℕ) + 1) % n then (1 : ℝ) else 0

/-- Definitional expansion of `cyclePermMatrix`. -/
theorem cyclePermMatrix_def (n : ℕ) :
    cyclePermMatrix n =
      Matrix.of fun (i j : Fin n) => if (j : ℕ) = ((i : ℕ) + 1) % n then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `cyclePermMatrix`. -/
@[simp, grind =]
theorem cyclePermMatrix_apply (n : ℕ) (i j : Fin n) :
    cyclePermMatrix n i j = if (j : ℕ) = ((i : ℕ) + 1) % n then 1 else 0 :=
  rfl

/-- For `1 ≤ n`, the columns of `cyclePermMatrix n` are `(e^{n-1}, e^0, …, e^{n-2})`. -/
theorem cyclePermMatrix_col_eq {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (fun i => cyclePermMatrix n i j) =
      Pi.single (if (j : ℕ) = 0 then ⟨n - 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩)
        (1 : ℝ) := by
  ext i
  simp only [cyclePermMatrix_apply, Pi.single_apply]
  have hiff : (j : ℕ) = ((i : ℕ) + 1) % n ↔
      i = (if (j : ℕ) = 0 then ⟨n - 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩) := by
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, ↓reduceIte]
      constructor
      · intro hmod
        by_cases hlast : (i : ℕ) + 1 = n
        · exact Fin.ext (by dsimp; omega)
        · have hlt : (i : ℕ) + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt] at hmod
          omega
      · rintro rfl
        dsimp only
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    · simp only [hj0, ↓reduceIte]
      constructor
      · intro hmod
        by_cases hlast : (i : ℕ) + 1 = n
        · rw [hlast, Nat.mod_self] at hmod
          exact absurd hmod hj0
        · have hlt : (i : ℕ) + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt] at hmod
          exact Fin.ext (by dsimp; omega)
      · rintro rfl
        dsimp only
        have hlt : (j : ℕ) - 1 + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
  simp only [hiff]

/-- Entrywise formula for powers `(cyclePermMatrix n) ^ r` when `0 < n`. -/
theorem cyclePermMatrix_pow_apply {n : ℕ} (hn : 0 < n) (r : ℕ) (i j : Fin n) :
    ((cyclePermMatrix n) ^ r) i j = if (j : ℕ) = ((i : ℕ) + r) % n then 1 else 0 := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
    by_cases hij : i = j
    · subst hij; simp
    · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [hij, hjne]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin n := ⟨((i : ℕ) + r) % n, Nat.mod_lt _ hn⟩
    rw [Finset.sum_eq_single k₀]
    · rw [ih k₀]
      simp only [k₀, ↓reduceIte, one_mul, cyclePermMatrix_apply, Nat.mod_add_mod, add_assoc]
    · intro k _ hk
      have hkne : (k : ℕ) ≠ ((i : ℕ) + r) % n := fun h => hk (Fin.ext h)
      rw [ih k]
      simp only [hkne, ↓reduceIte, zero_mul]
    · intro hkmem
      exact absurd (Finset.mem_univ k₀) hkmem

/-- The cycle-permutation polynomial matrix `∑ r : Fin n, α r • (cyclePermMatrix n) ^ (r : ℕ)`. -/
def cyclePolyMatrix {n : ℕ} (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ r : Fin n, α r • (cyclePermMatrix n) ^ (r : ℕ)

/-- Definitional expansion of `cyclePolyMatrix`. -/
theorem cyclePolyMatrix_def {n : ℕ} (α : Fin n → ℝ) :
    cyclePolyMatrix α = ∑ r : Fin n, α r • (cyclePermMatrix n) ^ (r : ℕ) :=
  rfl

/-- Entrywise evaluation of `cyclePolyMatrix α` for `1 ≤ n`: `cyclePolyMatrix α i j = α (j - i)`.
-/
theorem cyclePolyMatrix_apply {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) (i j : Fin n) :
    cyclePolyMatrix α i j = α (j - i) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [cyclePolyMatrix_def, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j - i)]
  · rw [cyclePermMatrix_pow_apply (by omega)]
    have hval : (j : ℕ) = ((i : ℕ) + ((j - i : Fin n) : ℕ)) % n := by
      calc (j : ℕ) = ((i + (j - i) : Fin n) : ℕ) := by rw [add_sub_cancel]
        _ = ((i : ℕ) + ((j - i : Fin n) : ℕ)) % n := Fin.val_add i (j - i)
    simp only [hval, ↓reduceIte, mul_one]
  · intro r _ hr
    rw [cyclePermMatrix_pow_apply (by omega)]
    have hne : (j : ℕ) ≠ ((i : ℕ) + (r : ℕ)) % n := by
      intro heq
      apply hr
      have hir : i + r = j := Fin.ext (by rw [Fin.val_add]; exact heq.symm)
      exact eq_sub_of_add_eq' hir
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (j - i)) hmem

/-- For `1 ≤ n`, `cyclePolyMatrix α` equals `(Matrix.circulant α)ᵀ`. -/
theorem cyclePolyMatrix_eq_transpose_circulant {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) :
    cyclePolyMatrix α = (Matrix.circulant α)ᵀ := by
  ext i j
  rw [cyclePolyMatrix_apply hn, Matrix.transpose_apply, Matrix.circulant_apply]

/-- The diagonal product of `cyclePolyMatrix α` equals `(α 0) ^ n` when `1 ≤ n`. -/
theorem diagProd_cyclePolyMatrix {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) :
    diagProd (cyclePolyMatrix α) = α ⟨0, by omega⟩ ^ n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [diagProd_def]
  have hconst : ∀ i : Fin n, cyclePolyMatrix α i i = α ⟨0, by omega⟩ := fun i => by
    rw [cyclePolyMatrix_apply hn, sub_self]
    rfl
  simp_rw [hconst, Finset.prod_const, Finset.card_fin]

/-- The cyclic product of `cyclePolyMatrix α` equals `(α 1) ^ n` when `2 ≤ n`. -/
theorem cyclicProd_cyclePolyMatrix {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℝ) :
    cyclicProd (cyclePolyMatrix α) = α ⟨1, by omega⟩ ^ n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [cyclicProd_def]
  split_ifs with hpos
  · have hconst : ∀ i : Fin n,
        cyclePolyMatrix α i ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hpos⟩ = α ⟨1, by omega⟩ :=
      fun i => by
        rw [cyclePolyMatrix_apply (by omega)]
        congr 1
        have hsucc : (⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) =
            i + ⟨1, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add])
        rw [hsucc, add_sub_cancel_left]
    simp_rw [hconst, Finset.prod_const, Finset.card_fin]
  · exact absurd (by omega : 0 < n) hpos

/-- For `2 ≤ n` and `α ⟨0, _⟩ ≠ 0`, `cyclePolyMatrix α` is inverse cyclic if and only if
`α r = α ⟨1, _⟩ ^ (r : ℕ) / α ⟨0, _⟩ ^ ((r : ℕ) - 1)` for all `2 ≤ (r : ℕ)`. -/
theorem isInverseCyclic_cyclePolyMatrix_iff {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ}
    (h0 : α ⟨0, by omega⟩ ≠ 0) :
    IsInverseCyclic (cyclePolyMatrix α) ↔
      ∀ r : Fin n, 2 ≤ (r : ℕ) →
        α r = α ⟨1, by omega⟩ ^ (r : ℕ) / α ⟨0, by omega⟩ ^ ((r : ℕ) - 1) := by
  let _ : NeZero n := ⟨by omega⟩
  let a0 : ℝ := α ⟨0, by omega⟩
  let a1 : ℝ := α ⟨1, by omega⟩
  have hzero : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext rfl
  constructor
  · intro hcyc r hr
    have hind : ∀ k : ℕ, ∀ hk : k < n, 2 ≤ k →
        α ⟨k, hk⟩ = a1 ^ k / a0 ^ (k - 1) := by
      intro k
      induction k with
      | zero => intro _ hk2; omega
      | succ k ih =>
        intro hk hk2
        by_cases hk1 : k = 1
        · subst hk1
          have hup := hcyc.upper_eq (i := ⟨0, by omega⟩) (k := ⟨1, by omega⟩)
            (j := ⟨2, hk⟩) (Fin.lt_def.2 Nat.zero_lt_one) (Fin.lt_def.2 Nat.one_lt_two)
          rw [cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega),
            cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega)] at hup
          have hs20 : (⟨2, hk⟩ : Fin n) - ⟨0, by omega⟩ = ⟨2, hk⟩ := by
            rw [← hzero, sub_zero]
          have hs10 : (⟨1, by omega⟩ : Fin n) - ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
            rw [← hzero, sub_zero]
          have hle12 : (⟨1, by omega⟩ : Fin n) ≤ ⟨2, hk⟩ := Fin.le_def.2 (Nat.le_succ 1)
          have hs21 : (⟨2, hk⟩ : Fin n) - ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext
            rw [Fin.coe_sub_iff_le.mpr hle12]
            rfl
          have hs11 : (⟨1, by omega⟩ : Fin n) - ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
            rw [sub_self, hzero]
          rw [hs20, hs10, hs21, hs11] at hup
          change α ⟨2, hk⟩ = a1 * a1 / a0 at hup
          rw [hup]
          ring
        · have hk_ge2 : 2 ≤ k := by omega
          have hk_lt : k < n := by omega
          have hk_pos : 0 < k := by omega
          have hup := hcyc.upper_eq (i := ⟨0, by omega⟩) (k := ⟨k, hk_lt⟩)
            (j := ⟨k + 1, hk⟩) (Fin.lt_def.2 hk_pos) (Fin.lt_def.2 (Nat.lt_succ_self k))
          rw [cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega),
            cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega)] at hup
          have hs1 : (⟨k + 1, hk⟩ : Fin n) - ⟨0, by omega⟩ = ⟨k + 1, hk⟩ := by
            rw [← hzero, sub_zero]
          have hs2 : (⟨k, hk_lt⟩ : Fin n) - ⟨0, by omega⟩ = ⟨k, hk_lt⟩ := by
            rw [← hzero, sub_zero]
          have hlek : (⟨k, hk_lt⟩ : Fin n) ≤ ⟨k + 1, hk⟩ := Fin.le_def.2 (Nat.le_succ k)
          have hs3 : (⟨k + 1, hk⟩ : Fin n) - ⟨k, hk_lt⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext
            rw [Fin.coe_sub_iff_le.mpr hlek]
            dsimp only
            omega
          have hs4 : (⟨k, hk_lt⟩ : Fin n) - ⟨k, hk_lt⟩ = ⟨0, by omega⟩ := by
            rw [sub_self, hzero]
          rw [hs1, hs2, hs3, hs4, ih hk_lt hk_ge2] at hup
          change α ⟨k + 1, hk⟩ = (a1 ^ k / a0 ^ (k - 1)) * a1 / a0 at hup
          rw [hup]
          have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hk_sub, pow_succ a1 k, pow_succ a0 (k - 1)]
          field_simp
    exact hind (r : ℕ) r.isLt hr
  · intro hpow
    have hge1 : ∀ r : Fin n, 1 ≤ (r : ℕ) → α r = a1 ^ (r : ℕ) / a0 ^ ((r : ℕ) - 1) := by
      intro r hr1
      by_cases hr2 : 2 ≤ (r : ℕ)
      · exact hpow r hr2
      · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq]
        simp [a1]
    have hstep : ∀ {u v w : ℕ}, 1 ≤ u → 1 ≤ v → u + v = w →
        a1 ^ w / a0 ^ (w - 1) = (a1 ^ u / a0 ^ (u - 1)) * (a1 ^ v / a0 ^ (v - 1)) / a0 := by
      intro u v w hu hv huv
      obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu
      obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv
      have hw : w = u' + v' + 2 := by omega
      rw [hw]
      have hsub1 : u' + 1 - 1 = u' := by omega
      have hsub2 : v' + 1 - 1 = v' := by omega
      have hsub3 : u' + v' + 2 - 1 = u' + v' + 1 := by omega
      rw [hsub1, hsub2, hsub3]
      have ha0 : a0 ≠ 0 := h0
      field_simp
      simp only [pow_add, pow_succ]
      ring
    rw [isInverseCyclic_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [cyclePolyMatrix_apply (by omega), sub_self, hzero]
      exact h0
    · intro i k j hik hkj
      rw [cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega),
        cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega), sub_self, hzero]
      have hji_val : ((j - i : Fin n) : ℕ) = (j : ℕ) - (i : ℕ) :=
        Fin.coe_sub_iff_le.mpr (le_of_lt (lt_trans hik hkj))
      have hki_val : ((k - i : Fin n) : ℕ) = (k : ℕ) - (i : ℕ) :=
        Fin.coe_sub_iff_le.mpr (le_of_lt hik)
      have hjk_val : ((j - k : Fin n) : ℕ) = (j : ℕ) - (k : ℕ) :=
        Fin.coe_sub_iff_le.mpr (le_of_lt hkj)
      have hik_v : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik
      have hkj_v : (k : ℕ) < (j : ℕ) := Fin.lt_def.1 hkj
      rw [hge1 (j - i) (by omega), hge1 (k - i) (by omega), hge1 (j - k) (by omega)]
      exact hstep (by omega) (by omega) (by omega)
    · intro i j hji hi
      let last : Fin n := ⟨n - 1, by omega⟩
      rw [cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega),
        cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega), sub_self, hzero]
      have hj_lt_i : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
      have hji_val : ((j - i : Fin n) : ℕ) = n - (i : ℕ) + (j : ℕ) := by
        rw [Fin.coe_sub_iff_lt.mpr hji]
        omega
      have hilast : i ≤ last := Fin.le_def.2 (by dsimp [last]; omega)
      have hli_val : ((last - i : Fin n) : ℕ) = n - 1 - (i : ℕ) :=
        Fin.coe_sub_iff_le.mpr hilast
      have hj_lt_last : j < last := Fin.lt_def.2 (by dsimp [last]; omega)
      have hjl_val : ((j - last : Fin n) : ℕ) = (j : ℕ) + 1 := by
        rw [Fin.coe_sub_iff_lt.mpr hj_lt_last]
        dsimp [last]
        omega
      rw [hge1 (j - i) (by omega), hge1 (last - i) (by omega), hge1 (j - last) (by omega)]
      exact hstep (by omega) (by omega) (by omega)
    · intro i j hji hi
      let zero : Fin n := ⟨0, by omega⟩
      rw [cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega),
        cyclePolyMatrix_apply (by omega), cyclePolyMatrix_apply (by omega), sub_self, hzero]
      by_cases hj0 : (j : ℕ) = 0
      · have hjeq : j = zero := Fin.ext hj0
        rw [hjeq, sub_self, hzero, mul_div_cancel_right₀ _ h0]
      · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have hji_val : ((j - i : Fin n) : ℕ) = (j : ℕ) + 1 := by
          rw [Fin.coe_sub_iff_lt.mpr hji]
          omega
        have h0i : zero < i := Fin.lt_def.2 (by dsimp [zero]; omega)
        have h0i_val : ((zero - i : Fin n) : ℕ) = 1 := by
          rw [Fin.coe_sub_iff_lt.mpr h0i]
          dsimp [zero]
          omega
        have hj0_val : ((j - zero : Fin n) : ℕ) = (j : ℕ) := by
          rw [show zero = (0 : Fin n) from hzero.symm, sub_zero]
        rw [hge1 (j - i) (by omega), hge1 (zero - i) (by omega), hge1 (j - zero) (by omega)]
        exact hstep (by omega) (by omega) (by omega)

/-- Characterization of nonnegative cycle-polynomial matrices `A := cyclePolyMatrix α` that are
inverse $M$-matrices with `nonzeroDigraph A⁻¹ = loopedCycleDigraph n`: `A` is entrywise positive,
`α ⟨1, _⟩ < α ⟨0, _⟩`, `0 < α ⟨1, _⟩`, and `α r = α ⟨1, _⟩ ^ r / α ⟨0, _⟩ ^ (r - 1)` for
`2 ≤ r`. -/
theorem isInverseMMatrix_cyclePolyMatrix_iff {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ}
    (hnn : ∀ i, 0 ≤ α i) :
    (IsInverseMMatrix (cyclePolyMatrix α) ∧
        nonzeroDigraph (cyclePolyMatrix α)⁻¹ = loopedCycleDigraph n) ↔
      IsEntrywisePos (cyclePolyMatrix α) ∧
        α ⟨1, by omega⟩ < α ⟨0, by omega⟩ ∧
        0 < α ⟨1, by omega⟩ ∧
        (∀ r : Fin n, 2 ≤ (r : ℕ) →
          α r = α ⟨1, by omega⟩ ^ (r : ℕ) / α ⟨0, by omega⟩ ^ ((r : ℕ) - 1)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hzero : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [← matrixDigraph_eq_nonzeroDigraph, matrixDigraph_eq_loopedCycleDigraph_iff,
    isInverseMMatrix_and_isBdsw_inv_iff hn, diagProd_cyclePolyMatrix (by omega),
    cyclicProd_cyclePolyMatrix hn]
  constructor
  · rintro ⟨hpos, hdc, hcyc⟩
    have ha0_pos : 0 < α ⟨0, by omega⟩ := by
      have h00 := hpos ⟨0, by omega⟩ ⟨0, by omega⟩
      rwa [cyclePolyMatrix_apply (by omega), sub_self, hzero] at h00
    have ha1_pos : 0 < α ⟨1, by omega⟩ := by
      have h01 := hpos ⟨0, by omega⟩ ⟨1, by omega⟩
      rwa [cyclePolyMatrix_apply (by omega), ← hzero, sub_zero] at h01
    have hpow_lt : α ⟨1, by omega⟩ ^ n < α ⟨0, by omega⟩ ^ n := sub_pos.mp hdc
    have hlt : α ⟨1, by omega⟩ < α ⟨0, by omega⟩ :=
      (pow_lt_pow_iff_left₀ (hnn ⟨1, by omega⟩) (hnn ⟨0, by omega⟩) (by omega)).mp hpow_lt
    have hform := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_pos.ne').mp hcyc
    exact ⟨hpos, hlt, ha1_pos, hform⟩
  · rintro ⟨hpos, hlt, ha1_pos, hform⟩
    have ha0_pos : 0 < α ⟨0, by omega⟩ := lt_trans ha1_pos hlt
    have hpow_lt : α ⟨1, by omega⟩ ^ n < α ⟨0, by omega⟩ ^ n :=
      pow_lt_pow_left₀ hlt (hnn ⟨1, by omega⟩) (by omega)
    have hcyc := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_pos.ne').mpr hform
    exact ⟨hpos, sub_pos.mpr hpow_lt, hcyc⟩

/-- Characterization of nonpositive cycle-polynomial matrices `A := cyclePolyMatrix α` that are
inverse $N$-matrices with `nonzeroDigraph A⁻¹ = loopedCycleDigraph n`: `A` is entrywise negative,
`α ⟨1, _⟩ < α ⟨0, _⟩ < 0`, and `α r = α ⟨1, _⟩ ^ r / α ⟨0, _⟩ ^ (r - 1)` for `2 ≤ r`. -/
theorem isInverseNMatrix_cyclePolyMatrix_iff {n : ℕ} (hn : 2 ≤ n) {α : Fin n → ℝ}
    (hnp : ∀ i, α i ≤ 0) :
    (IsInverseNMatrix (cyclePolyMatrix α) ∧
        nonzeroDigraph (cyclePolyMatrix α)⁻¹ = loopedCycleDigraph n) ↔
      IsEntrywiseNeg (cyclePolyMatrix α) ∧
        α ⟨1, by omega⟩ < α ⟨0, by omega⟩ ∧
        α ⟨0, by omega⟩ < 0 ∧
        (∀ r : Fin n, 2 ≤ (r : ℕ) →
          α r = α ⟨1, by omega⟩ ^ (r : ℕ) / α ⟨0, by omega⟩ ^ ((r : ℕ) - 1)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hzero : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [← matrixDigraph_eq_nonzeroDigraph, matrixDigraph_eq_loopedCycleDigraph_iff]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [isInverseNMatrix_and_isBdsw_inv_iff_of_even heven, diagProd_cyclePolyMatrix (by omega),
      cyclicProd_cyclePolyMatrix hn]
    have hp0 : (-α ⟨0, by omega⟩) ^ n = α ⟨0, by omega⟩ ^ n := heven.neg_pow _
    have hp1 : (-α ⟨1, by omega⟩) ^ n = α ⟨1, by omega⟩ ^ n := heven.neg_pow _
    have ha0_neg_nonneg : 0 ≤ -α ⟨0, by omega⟩ := neg_nonneg.mpr (hnp ⟨0, by omega⟩)
    have ha1_neg_nonneg : 0 ≤ -α ⟨1, by omega⟩ := neg_nonneg.mpr (hnp ⟨1, by omega⟩)
    constructor
    · rintro ⟨hneg, hcyc, hdc⟩
      have ha0_neg : α ⟨0, by omega⟩ < 0 := by
        have h00 := hneg ⟨0, by omega⟩ ⟨0, by omega⟩
        rwa [cyclePolyMatrix_apply (by omega), sub_self, hzero] at h00
      have hpow_lt : (-α ⟨0, by omega⟩) ^ n < (-α ⟨1, by omega⟩) ^ n := by
        rw [hp0, hp1]
        exact sub_neg.mp hdc
      have hneg_lt : -α ⟨0, by omega⟩ < -α ⟨1, by omega⟩ :=
        (pow_lt_pow_iff_left₀ ha0_neg_nonneg ha1_neg_nonneg (by omega)).mp hpow_lt
      have hlt : α ⟨1, by omega⟩ < α ⟨0, by omega⟩ := by linarith
      have hform := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_neg.ne).mp hcyc
      exact ⟨hneg, hlt, ha0_neg, hform⟩
    · rintro ⟨hneg, hlt, ha0_neg, hform⟩
      have hneg_lt : -α ⟨0, by omega⟩ < -α ⟨1, by omega⟩ := by linarith
      have hpow_lt : α ⟨0, by omega⟩ ^ n < α ⟨1, by omega⟩ ^ n := by
        rw [← hp0, ← hp1]
        exact pow_lt_pow_left₀ hneg_lt ha0_neg_nonneg (by omega)
      have hcyc := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_neg.ne).mpr hform
      exact ⟨hneg, hcyc, sub_neg.mpr hpow_lt⟩
  · rw [isInverseNMatrix_and_isBdsw_inv_iff_of_odd hodd, diagProd_cyclePolyMatrix (by omega),
      cyclicProd_cyclePolyMatrix hn]
    have hp0 : (-α ⟨0, by omega⟩) ^ n = -(α ⟨0, by omega⟩ ^ n) := hodd.neg_pow _
    have hp1 : (-α ⟨1, by omega⟩) ^ n = -(α ⟨1, by omega⟩ ^ n) := hodd.neg_pow _
    have ha0_neg_nonneg : 0 ≤ -α ⟨0, by omega⟩ := neg_nonneg.mpr (hnp ⟨0, by omega⟩)
    have ha1_neg_nonneg : 0 ≤ -α ⟨1, by omega⟩ := neg_nonneg.mpr (hnp ⟨1, by omega⟩)
    constructor
    · rintro ⟨hneg, hcyc, hdc⟩
      have ha0_neg : α ⟨0, by omega⟩ < 0 := by
        have h00 := hneg ⟨0, by omega⟩ ⟨0, by omega⟩
        rwa [cyclePolyMatrix_apply (by omega), sub_self, hzero] at h00
      have hpow_lt : (-α ⟨0, by omega⟩) ^ n < (-α ⟨1, by omega⟩) ^ n := by
        rw [hp0, hp1]
        linarith
      have hneg_lt : -α ⟨0, by omega⟩ < -α ⟨1, by omega⟩ :=
        (pow_lt_pow_iff_left₀ ha0_neg_nonneg ha1_neg_nonneg (by omega)).mp hpow_lt
      have hlt : α ⟨1, by omega⟩ < α ⟨0, by omega⟩ := by linarith
      have hform := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_neg.ne).mp hcyc
      exact ⟨hneg, hlt, ha0_neg, hform⟩
    · rintro ⟨hneg, hlt, ha0_neg, hform⟩
      have hneg_lt : -α ⟨0, by omega⟩ < -α ⟨1, by omega⟩ := by linarith
      have hpow_lt : (-α ⟨0, by omega⟩) ^ n < (-α ⟨1, by omega⟩) ^ n :=
        pow_lt_pow_left₀ hneg_lt ha0_neg_nonneg (by omega)
      rw [hp0, hp1] at hpow_lt
      have hcyc := (isInverseCyclic_cyclePolyMatrix_iff hn ha0_neg.ne).mpr hform
      exact ⟨hneg, hcyc, by linarith⟩

/-- Explicit $3 \times 3$ cycle-polynomial witness for an inverse $M$-matrix with bdsw inverse. -/
theorem exampleCyclePolyMMatrix :
    let α : Fin 3 → ℝ := ![4, 2, 1]
    IsInverseMMatrix (cyclePolyMatrix α) ∧
      nonzeroDigraph (cyclePolyMatrix α)⁻¹ = loopedCycleDigraph 3 := by
  intro α
  rw [isInverseMMatrix_cyclePolyMatrix_iff (by decide) (fun i => by fin_cases i <;> norm_num [α])]
  refine ⟨fun i j => ?_, by norm_num [α], by norm_num [α], fun r hr => ?_⟩
  · rw [cyclePolyMatrix_apply (by decide)]
    fin_cases i <;> fin_cases j <;> norm_num [α]
  · fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · norm_num [α]

/-- Explicit $3 \times 3$ odd-order cycle-polynomial witness for an inverse $N$-matrix with bdsw
inverse. -/
theorem exampleCyclePolyNMatrixOdd :
    let α : Fin 3 → ℝ := ![-2, -4, -8]
    IsInverseNMatrix (cyclePolyMatrix α) ∧
      nonzeroDigraph (cyclePolyMatrix α)⁻¹ = loopedCycleDigraph 3 := by
  intro α
  rw [isInverseNMatrix_cyclePolyMatrix_iff (by decide) (fun i => by fin_cases i <;> norm_num [α])]
  refine ⟨fun i j => ?_, by norm_num [α], by norm_num [α], fun r hr => ?_⟩
  · rw [cyclePolyMatrix_apply (by decide)]
    fin_cases i <;> fin_cases j <;> norm_num [α]
  · fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · norm_num [α]

/-- Explicit $4 \times 4$ even-order cycle-polynomial witness for an inverse $N$-matrix with bdsw
inverse. -/
theorem exampleCyclePolyNMatrixEven :
    let α : Fin 4 → ℝ := ![-1, -2, -4, -8]
    IsInverseNMatrix (cyclePolyMatrix α) ∧
      nonzeroDigraph (cyclePolyMatrix α)⁻¹ = loopedCycleDigraph 4 := by
  intro α
  rw [isInverseNMatrix_cyclePolyMatrix_iff (by decide) (fun i => by fin_cases i <;> norm_num [α])]
  refine ⟨fun i j => ?_, by norm_num [α], by norm_num [α], fun r hr => ?_⟩
  · rw [cyclePolyMatrix_apply (by decide)]
    fin_cases i <;> fin_cases j <;> norm_num [α]
  · fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · norm_num [α]
    · norm_num [α]

end CyclePolynomial

end Papers.arxiv_2412_00003

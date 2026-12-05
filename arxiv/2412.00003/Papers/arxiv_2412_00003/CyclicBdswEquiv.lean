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

public import Papers.arxiv_2412_00003.InverseCyclic
public import Papers.arxiv_2412_00003.DigraphInverse

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of Inverse Cyclic and BDSW Matrices

This module formalizes the explicit inverse formula for nonsingular inverse cyclic matrices,
the main equivalence theorem relating nonsingular full inverse cyclic matrices to matrices whose
inverses have the bi-diagonal south-west (bdsw) structure, the accompanying $3 \times 3$ examples,
and the constant diagonal-product identity for nonsingular inverse cyclic matrices.

## Main declarations

- `Papers.arxiv_2412_00003.cyclicInvMatrix`: the explicit candidate inverse matrix in terms of
  deleted diagonal products, superdiagonal and south-west entries, and `diagProd A - cyclicProd A`.
- `Papers.arxiv_2412_00003.cyclicInvMatrix_isBdsw`: for `2 ≤ n`, `cyclicInvMatrix A` is bdsw
  whenever `A` is full, inverse cyclic, and `diagProd A - cyclicProd A ≠ 0`.
- `Papers.arxiv_2412_00003.mul_cyclicInvMatrix_eq_one` and
  `Papers.arxiv_2412_00003.inv_eq_cyclicInvMatrix`: for `2 ≤ n`, any nonsingular inverse cyclic
  matrix `A` (without requiring fullness) satisfies `A * cyclicInvMatrix A = 1` and
  `A⁻¹ = cyclicInvMatrix A`.
- `Papers.arxiv_2412_00003.det_eq_zero_of_row_support_card_lt`: determinant vanishing when a
  subset of rows is supported on strictly fewer columns.
- `Papers.arxiv_2412_00003.isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv`: for a nonsingular
  square matrix `A`, `(IsFullMatrix A ∧ IsInverseCyclic A) ↔ IsBdsw A⁻¹`.
- `Papers.arxiv_2412_00003.example212MatrixA`, `Papers.arxiv_2412_00003.example212MatrixB`,
  `Papers.arxiv_2412_00003.example212MatrixC`, `Papers.arxiv_2412_00003.example212MatrixCInv`:
  concrete $3 \times 3$ positive and negative instances illustrating the equivalence.
- `Papers.arxiv_2412_00003.IsInverseCyclic.self_mul_inv_self_eq` and
  `Papers.arxiv_2412_00003.IsInverseCyclic.self_mul_inv_self_eq_succ`: the identity
  `A i i * A⁻¹ i i = diagProd A / (diagProd A - cyclicProd A)` for nonsingular inverse cyclic
  matrices of order `2 ≤ n`.

## Source correspondence

Formalizes `main.tex`, lines 405–542:
- Theorem 2.11 and eq. (2.4): `cyclicInvMatrix`,
  `cyclicInvMatrix_isBdsw`, `mul_cyclicInvMatrix_eq_one`, `inv_eq_cyclicInvMatrix`,
  `isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv`.
- Example 2.12: `example212MatrixA`,
  `example212MatrixB`, `example212MatrixC`, `example212MatrixCInv`, and accompanying lemmas.
- Remark 2.13 (diagonal entry product identity): `IsInverseCyclic.self_mul_inv_self_eq`,
  `IsInverseCyclic.self_mul_inv_self_eq_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

section ExplicitInverse

variable {n : ℕ} {K : Type*} [Field K]

/-- Explicit candidate inverse of a nonsingular inverse cyclic matrix `A` of order `n ≥ 2`. -/
def cyclicInvMatrix (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i = j then
      (∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A)
    else if (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) then
      -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) / (diagProd A - cyclicProd A)
    else 0

/-- Definitional unfolding of `cyclicInvMatrix`. -/
theorem cyclicInvMatrix_def (A : Matrix (Fin n) (Fin n) K) :
    cyclicInvMatrix A =
      Matrix.of fun i j =>
        if i = j then
          (∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A)
        else if (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) then
          -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) / (diagProd A - cyclicProd A)
        else 0 :=
  rfl

/-- Entrywise evaluation of `cyclicInvMatrix A`. -/
@[simp, grind =]
theorem cyclicInvMatrix_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    cyclicInvMatrix A i j =
      if i = j then
        (∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A)
      else if (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) then
        -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) / (diagProd A - cyclicProd A)
      else 0 :=
  rfl

/-- Diagonal entry of `cyclicInvMatrix A`. -/
theorem cyclicInvMatrix_apply_self (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    cyclicInvMatrix A i i =
      (∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A) := by
  simp

/-- Superdiagonal entry of `cyclicInvMatrix A`. -/
theorem cyclicInvMatrix_apply_superdiag (A : Matrix (Fin n) (Fin n) K) {i j : Fin n}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    cyclicInvMatrix A i j =
      -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) / (diagProd A - cyclicProd A) := by
  have hne : i ≠ j := fun h => by subst h; omega
  rw [cyclicInvMatrix_apply]
  split_ifs with hdiag hsup
  · exact absurd hdiag hne
  · rfl
  · exact absurd (Or.inl hij) hsup

/-- South-west corner entry of `cyclicInvMatrix A` for `2 ≤ n`. -/
theorem cyclicInvMatrix_apply_southwest (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K) {i j : Fin n}
    (hi : (i : ℕ) + 1 = n) (hj : (j : ℕ) = 0) :
    cyclicInvMatrix A i j =
      -(A i j * ∏ k ∈ (Finset.univ.erase i).erase j, A k k) / (diagProd A - cyclicProd A) := by
  have hne : i ≠ j := fun h => by subst h; omega
  rw [cyclicInvMatrix_apply]
  split_ifs with hdiag hsup
  · exact absurd hdiag hne
  · rfl
  · exact absurd (Or.inr ⟨hi, hj⟩) hsup

/-- Off-support entry of `cyclicInvMatrix A` vanishes. -/
theorem cyclicInvMatrix_apply_other (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (h1 : i ≠ j)
    (h2 : (j : ℕ) ≠ (i : ℕ) + 1) (h3 : ¬((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)) :
    cyclicInvMatrix A i j = 0 := by
  rw [cyclicInvMatrix_apply]
  split_ifs with hdiag hsup
  · exact absurd hdiag h1
  · rcases hsup with h | h
    · exact absurd h h2
    · exact absurd h h3
  · rfl

/-- For `2 ≤ n`, if `A` is full, inverse cyclic, and `diagProd A - cyclicProd A ≠ 0`, then
`cyclicInvMatrix A` is a bdsw matrix. -/
theorem cyclicInvMatrix_isBdsw (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hfull : IsFullMatrix A) (hA : IsInverseCyclic A)
    (hdc : diagProd A - cyclicProd A ≠ 0) :
    IsBdsw (cyclicInvMatrix A) := by
  rw [isBdsw_iff]
  intro i j
  constructor
  · intro hne
    by_contra hnot
    have h1 : i ≠ j := fun h => hnot (.inl h)
    have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hnot (.inr (.inl h))
    have h3 : ¬((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) := fun h => hnot (.inr (.inr h))
    exact hne (cyclicInvMatrix_apply_other A h1 h2 h3)
  · rintro (rfl | hsup | ⟨hi, hj⟩)
    · rw [cyclicInvMatrix_apply_self]
      refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hA.diag_ne_zero k) hdc
    · rw [cyclicInvMatrix_apply_superdiag A hsup]
      refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hfull.apply_ne_zero i j) ?_)) hdc
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hA.diag_ne_zero k
    · rw [cyclicInvMatrix_apply_southwest hn A hi hj]
      refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hfull.apply_ne_zero i j) ?_)) hdc
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hA.diag_ne_zero k

/-- For `2 ≤ n`, any nonsingular inverse cyclic matrix `A` has `cyclicInvMatrix A` as its right
inverse, without requiring `A` to be full. -/
theorem mul_cyclicInvMatrix_eq_one (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsInverseCyclic A) (hu : IsUnit A) :
    A * cyclicInvMatrix A = 1 := by
  have hdc : diagProd A - cyclicProd A ≠ 0 := (hA.isUnit_iff hn).mp hu
  have hd : diagProd A ≠ 0 := hA.diagProd_ne_zero
  ext i j
  let B := cyclicInvMatrix A
  let jprev : Fin n :=
    if hj0 : (j : ℕ) = 0 then ⟨n - 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩
  have hjprev_ne : jprev ≠ j := by
    dsimp only [jprev]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hjprev_support : (j : ℕ) = (jprev : ℕ) + 1 ∨ ((jprev : ℕ) + 1 = n ∧ (j : ℕ) = 0) := by
    dsimp only [jprev]
    split_ifs with hj0
    · exact .inr ⟨by dsimp; omega, hj0⟩
    · exact .inl (by dsimp; omega)
  have hB_other : ∀ m : Fin n, m ≠ j → m ≠ jprev → B m j = 0 := by
    intro m hmj hmjp
    refine cyclicInvMatrix_apply_other A hmj ?_ ?_
    · intro hsup
      apply hmjp
      dsimp only [jprev]
      split_ifs with hj0
      · omega
      · exact Fin.ext (by dsimp; omega)
    · rintro ⟨hm_last, hj0⟩
      apply hmjp
      dsimp only [jprev]
      split_ifs
      exact Fin.ext (by dsimp; omega)
  have hsum : (A * B) i j = A i j * B j j + A i jprev * B jprev j := by
    change ∑ m : Fin n, A i m * B m j = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjprev_ne, Finset.mem_univ jprev⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase j).erase jprev, A i m * B m j = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      rw [hB_other m hm.2 hm.1, mul_zero]
    rw [hrest, add_zero]
  have hBjprev : B jprev j = -(A jprev j / A jprev jprev) * B j j := by
    have hBjp_eq : B jprev j =
        -(A jprev j * ∏ k ∈ (Finset.univ.erase jprev).erase j, A k k) /
          (diagProd A - cyclicProd A) := by
      rcases hjprev_support with hsup | ⟨hlast, hj0⟩
      · exact cyclicInvMatrix_apply_superdiag A hsup
      · exact cyclicInvMatrix_apply_southwest hn A hlast hj0
    have hBjj_eq : B j j = (∏ k ∈ Finset.univ.erase j, A k k) / (diagProd A - cyclicProd A) :=
      cyclicInvMatrix_apply_self A j
    have hprod_split :
        ∏ k ∈ Finset.univ.erase j, A k k =
          A jprev jprev * ∏ k ∈ (Finset.univ.erase jprev).erase j, A k k := by
      rw [Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (Finset.univ.erase j) (fun k => A k k)
        (Finset.mem_erase.mpr ⟨hjprev_ne, Finset.mem_univ jprev⟩)).symm
    have hdjp : A jprev jprev ≠ 0 := hA.diag_ne_zero jprev
    rw [hBjp_eq, hBjj_eq, hprod_split]
    field_simp
  have hfactor : (A * B) i j = (A i j - A i jprev * A jprev j / A jprev jprev) * B j j := by
    rw [hsum, hBjprev]
    ring
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hratio : A i jprev * A jprev i / A jprev jprev = (cyclicProd A / diagProd A) * A i i := by
      dsimp only [jprev]
      split_ifs with hi0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hieq]
        exact hA.zero_last_mul_last_zero hn
      · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        exact hA.self_pred_mul_pred_self hn hipos
    have hBii : B i i = (∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A) :=
      cyclicInvMatrix_apply_self A i
    have hdiag_erase : A i i * ∏ k ∈ Finset.univ.erase i, A k k = diagProd A := by
      rw [diagProd_def]
      exact Finset.mul_prod_erase Finset.univ (fun k => A k k) (Finset.mem_univ i)
    rw [hfactor, hratio, hBii]
    calc (A i i - cyclicProd A / diagProd A * A i i) *
          ((∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A))
        = (1 - cyclicProd A / diagProd A) *
            ((A i i * ∏ k ∈ Finset.univ.erase i, A k k) / (diagProd A - cyclicProd A)) := by ring
      _ = (1 - cyclicProd A / diagProd A) * (diagProd A / (diagProd A - cyclicProd A)) := by
          rw [hdiag_erase]
      _ = 1 := by field_simp
  · rw [Matrix.one_apply_ne hij, hfactor]
    have hzero : A i j - A i jprev * A jprev j / A jprev jprev = 0 := by
      dsimp only [jprev]
      split_ifs with hj0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hine : i ≠ ⟨0, by omega⟩ := hjeq ▸ hij
        rw [hjeq, hA.apply_zero_of_ne_zero hn hine, sub_self]
      · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        rw [hA.apply_of_ne_of_pos hn hij hjpos, sub_self]
    rw [hzero, zero_mul]

/-- For `2 ≤ n`, the inverse of a nonsingular inverse cyclic matrix `A` is `cyclicInvMatrix A`.
-/
theorem inv_eq_cyclicInvMatrix (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K} (hu : IsUnit A)
    (hA : IsInverseCyclic A) :
    A⁻¹ = cyclicInvMatrix A :=
  Matrix.inv_eq_right_inv (mul_cyclicInvMatrix_eq_one hn hA hu)

end ExplicitInverse

section MainTheorem

/-- If a subset `R_sub` of rows of a square matrix `M` is supported exclusively in a column subset
`C_sub` with `C_sub.card < R_sub.card`, then `M.det = 0`. -/
theorem det_eq_zero_of_row_support_card_lt {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {M : Matrix ι ι K} {R_sub C_sub : Finset ι} (hcard : C_sub.card < R_sub.card)
    (hzero : ∀ i ∈ R_sub, ∀ j ∉ C_sub, M i j = 0) :
    M.det = 0 := by
  refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli => ?_
  have hli_sub : LinearIndependent K (fun r : ↥R_sub => M r.1) :=
    hli.comp Subtype.val Subtype.val_injective
  have hli_proj : LinearIndependent K (fun r : ↥R_sub => fun c : ↥C_sub => M r.1 c.1) := by
    rw [Fintype.linearIndependent_iff] at hli_sub ⊢
    intro g hg
    apply hli_sub g
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hj : j ∈ C_sub
    · have hgj := congr_fun hg ⟨j, hj⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hgj
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [hzero r.1 r.2 j hj, mul_zero]
  have hle := hli_proj.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hle
  omega

private lemma det_submatrix_pair_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {u x v y : Fin n} (hux : u < x) (hvy : v < y)
    (hα : ({u, x} : Finset (Fin n)).card = 2)
    (hβ : ({v, y} : Finset (Fin n)).card = 2) :
    (A.submatrix (({u, x} : Finset (Fin n)).orderEmbOfFin hα)
      (({v, y} : Finset (Fin n)).orderEmbOfFin hβ)).det =
      A u v * A x y - A u y * A x v := by
  have heα : ![u, x] = ({u, x} : Finset (Fin n)).orderEmbOfFin hα := by
    refine Finset.orderEmbOfFin_unique hα (fun t => ?_) (fun a b hab => ?_)
    · fin_cases t <;> simp
    · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hux
  have heβ : ![v, y] = ({v, y} : Finset (Fin n)).orderEmbOfFin hβ := by
    refine Finset.orderEmbOfFin_unique hβ (fun t => ?_) (fun a b hab => ?_)
    · fin_cases t <;> simp
    · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hvy
  rw [← heα, ← heβ, Matrix.det_fin_two]
  simp

/-- A nonsingular square matrix `A` over a field is full and inverse cyclic if and only if its
inverse `A⁻¹` is a bdsw matrix. -/
theorem isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) :
    (IsFullMatrix A ∧ IsInverseCyclic A) ↔ IsBdsw A⁻¹ := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [isFullMatrix_iff, isInverseCyclic_iff, isBdsw_iff]
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i k => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · by_cases hn1 : n = 1
    · subst hn1
      have hdetA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
      have hA00 : A 0 0 ≠ 0 := by rwa [Matrix.det_fin_one] at hdetA
      have huInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
      have hdetInv : A⁻¹.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A⁻¹).mp huInv).ne_zero
      have hInv00 : A⁻¹ 0 0 ≠ 0 := by rwa [Matrix.det_fin_one] at hdetInv
      rw [isFullMatrix_iff, isInverseCyclic_iff, isBdsw_iff]
      constructor
      · intro _ i j
        fin_cases i
        fin_cases j
        exact ⟨fun _ => .inl rfl, fun _ => hInv00⟩
      · intro _
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i j
          fin_cases i
          fin_cases j
          exact hA00
        · intro i
          fin_cases i
          exact hA00
        · intro i k j hik
          fin_cases i
          fin_cases k
          exact absurd hik (lt_irrefl _)
        · intro i j hji
          fin_cases i
          fin_cases j
          exact absurd hji (lt_irrefl _)
        · intro i j hji
          fin_cases i
          fin_cases j
          exact absurd hji (lt_irrefl _)
    · have hn : 2 ≤ n := by omega
      constructor
      · rintro ⟨hfull, hcyc⟩
        have hdc : diagProd A - cyclicProd A ≠ 0 := (hcyc.isUnit_iff hn).mp hA
        rw [inv_eq_cyclicInvMatrix hn hA hcyc]
        exact cyclicInvMatrix_isBdsw hn hfull hcyc hdc
      · intro hB
        have huInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
        have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
        have hfull : IsFullMatrix A := by
          have hinv_full := hB.isFullMatrix_inv huInv
          rwa [Matrix.nonsing_inv_nonsing_inv A hdetA] at hinv_full
        refine ⟨hfull, ?_⟩
        have hdiag : ∀ i : Fin n, A i i ≠ 0 := fun i => hfull.apply_ne_zero i i
        rw [isInverseCyclic_iff_minor_sub A hdiag]
        refine ⟨?_, ?_, ?_⟩
        · intro i k j hik hkj
          let α : Finset (Fin n) := {i, k}
          let β : Finset (Fin n) := {k, j}
          have hα : α.card = 2 := Finset.card_pair hik.ne
          have hβ : β.card = 2 := Finset.card_pair hkj.ne
          have hαc : αᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hα]
          have hβc : βᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hβ]
          let eαc := αᶜ.orderEmbOfFin hαc
          let eβc := βᶜ.orderEmbOfFin hβc
          let M : Matrix (Fin (n - 2)) (Fin (n - 2)) K := (A⁻¹).submatrix eβc eαc
          let R_sub : Finset (Fin (n - 2)) := Finset.univ.filter fun r => (eβc r : ℕ) < (k : ℕ)
          let C_sub : Finset (Fin (n - 2)) := Finset.univ.filter fun c => (eαc c : ℕ) < (k : ℕ)
          have hsub_img : Finset.image eαc C_sub ⊂ Finset.image eβc R_sub := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i, ?_, ?_⟩
              · rw [Finset.mem_image]
                have hi_compl : i ∈ βᶜ := by
                  simp only [β, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
                  exact fun h => h.elim (fun heq => hik.ne heq) (fun heq => (hik.trans hkj).ne heq)
                have himg := Finset.image_orderEmbOfFin_univ βᶜ hβc
                rw [← himg, Finset.mem_image] at hi_compl
                obtain ⟨r, _, hr⟩ := hi_compl
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ Fin.lt_def.1 hik⟩, hr⟩
              · simp only [Finset.mem_image]
                rintro ⟨c, _, hc⟩
                have hic := Finset.orderEmbOfFin_mem αᶜ hαc c
                rw [hc] at hic
                simp [α] at hic
            · intro x hx
              rw [Finset.mem_image] at hx ⊢
              obtain ⟨c, hc, hcx⟩ := hx
              have hclt : (x : ℕ) < (k : ℕ) := hcx ▸ (Finset.mem_filter.mp hc).2
              have hx_compl : x ∈ βᶜ := by
                simp only [β, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
                intro h
                rcases h with rfl | rfl
                · exact lt_irrefl _ hclt
                · have hkj' := Fin.lt_def.1 hkj
                  omega
              have himg := Finset.image_orderEmbOfFin_univ βᶜ hβc
              rw [← himg, Finset.mem_image] at hx_compl
              obtain ⟨r, _, hr⟩ := hx_compl
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ hclt⟩, hr⟩
          have hcard : C_sub.card < R_sub.card := by
            have hc1 := Finset.card_image_of_injective C_sub eαc.injective
            have hc2 := Finset.card_image_of_injective R_sub eβc.injective
            rw [← hc1, ← hc2]
            exact Finset.card_lt_card hsub_img
          have hzero : ∀ r ∈ R_sub, ∀ c ∉ C_sub, M r c = 0 := by
            intro r hr c hc
            have hrlt : (eβc r : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hr).2
            have hcle : (k : ℕ) ≤ (eαc c : ℕ) := by
              have hc' := Finset.mem_filter.not.mp hc
              simp only [Finset.mem_univ, true_and, not_lt] at hc'
              exact hc'
            have hcne : eαc c ≠ k := by
              have hcmem := Finset.orderEmbOfFin_mem αᶜ hαc c
              intro heq
              rw [heq] at hcmem
              simp [α] at hcmem
            have hcne_val : (eαc c : ℕ) ≠ (k : ℕ) := fun h => hcne (Fin.ext h)
            exact hB.eq_zero_of_succ_lt (by omega : (eβc r : ℕ) + 1 < (eαc c : ℕ))
          have hMdet : M.det = 0 := det_eq_zero_of_row_support_card_lt hcard hzero
          have hAdet : (A.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det = 0 := by
            rw [det_submatrix_eq_inv_compl A hA hα hβ]
            change _ * M.det = 0
            rw [hMdet, mul_zero]
          rw [det_submatrix_pair_eq A hik hkj hα hβ] at hAdet
          linear_combination -hAdet
        · intro i j hji hi
          let last : Fin n := ⟨n - 1, by omega⟩
          have hil : i < last := Fin.lt_def.2 (by dsimp [last]; omega)
          have hjl : j < last := lt_trans hji hil
          let α : Finset (Fin n) := {i, last}
          let β : Finset (Fin n) := {j, last}
          have hα : α.card = 2 := Finset.card_pair hil.ne
          have hβ : β.card = 2 := Finset.card_pair hjl.ne
          have hαc : αᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hα]
          have hβc : βᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hβ]
          let eαc := αᶜ.orderEmbOfFin hαc
          let eβc := βᶜ.orderEmbOfFin hβc
          let M : Matrix (Fin (n - 2)) (Fin (n - 2)) K := (A⁻¹).submatrix eβc eαc
          let R_sub : Finset (Fin (n - 2)) := Finset.univ.filter fun r => (i : ℕ) ≤ (eβc r : ℕ)
          let C_sub : Finset (Fin (n - 2)) := Finset.univ.filter fun c => (i : ℕ) < (eαc c : ℕ)
          have hsub_img : Finset.image eαc C_sub ⊂ Finset.image eβc R_sub := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i, ?_, ?_⟩
              · rw [Finset.mem_image]
                have hi_compl : i ∈ βᶜ := by
                  simp only [β, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
                  exact fun h => h.elim (fun heq => hji.ne heq.symm) (fun heq => hil.ne heq)
                have himg := Finset.image_orderEmbOfFin_univ βᶜ hβc
                rw [← himg, Finset.mem_image] at hi_compl
                obtain ⟨r, _, hr⟩ := hi_compl
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ le_rfl⟩, hr⟩
              · simp only [Finset.mem_image]
                rintro ⟨c, _, hc⟩
                have hic := Finset.orderEmbOfFin_mem αᶜ hαc c
                rw [hc] at hic
                simp [α] at hic
            · intro x hx
              rw [Finset.mem_image] at hx ⊢
              obtain ⟨c, hc, hcx⟩ := hx
              have hclt : (i : ℕ) < (x : ℕ) := hcx ▸ (Finset.mem_filter.mp hc).2
              have hx_compl : x ∈ βᶜ := by
                have hcmem : x ∈ αᶜ := hcx ▸ Finset.orderEmbOfFin_mem αᶜ hαc c
                simp only [α, β, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
                  at hcmem ⊢
                intro h
                rcases h with rfl | rfl
                · have hji' := Fin.lt_def.1 hji
                  omega
                · exact hcmem (.inr rfl)
              have himg := Finset.image_orderEmbOfFin_univ βᶜ hβc
              rw [← himg, Finset.mem_image] at hx_compl
              obtain ⟨r, _, hr⟩ := hx_compl
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ le_of_lt hclt⟩, hr⟩
          have hcard : C_sub.card < R_sub.card := by
            have hc1 := Finset.card_image_of_injective C_sub eαc.injective
            have hc2 := Finset.card_image_of_injective R_sub eβc.injective
            rw [← hc1, ← hc2]
            exact Finset.card_lt_card hsub_img
          have hzero : ∀ r ∈ R_sub, ∀ c ∉ C_sub, M r c = 0 := by
            intro r hr c hc
            have hile : (i : ℕ) ≤ (eβc r : ℕ) := (Finset.mem_filter.mp hr).2
            have hcle : (eαc c : ℕ) ≤ (i : ℕ) := by
              have hc' := Finset.mem_filter.not.mp hc
              simp only [Finset.mem_univ, true_and, not_lt] at hc'
              exact hc'
            have hcne : eαc c ≠ i := by
              have hcmem := Finset.orderEmbOfFin_mem αᶜ hαc c
              intro heq
              rw [heq] at hcmem
              simp [α] at hcmem
            have hcne_val : (eαc c : ℕ) ≠ (i : ℕ) := fun h => hcne (Fin.ext h)
            have hrne : eβc r ≠ last := by
              have hrmem := Finset.orderEmbOfFin_mem βᶜ hβc r
              intro heq
              rw [heq] at hrmem
              simp [β] at hrmem
            have hrne_val : (eβc r : ℕ) ≠ n - 1 := fun h => hrne (Fin.ext h)
            have hr_lt : (eβc r : ℕ) < n := (eβc r).isLt
            refine hB.eq_zero_of_lt (Fin.lt_def.2 (by omega : (eαc c : ℕ) < (eβc r : ℕ))) ?_
            rintro ⟨hrlast, _⟩
            omega
          have hMdet : M.det = 0 := det_eq_zero_of_row_support_card_lt hcard hzero
          have hAdet : (A.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det = 0 := by
            rw [det_submatrix_eq_inv_compl A hA hα hβ]
            change _ * M.det = 0
            rw [hMdet, mul_zero]
          rw [det_submatrix_pair_eq A hil hjl hα hβ] at hAdet
          exact hAdet
        · intro i j hji hi
          let z : Fin n := ⟨0, by omega⟩
          let last : Fin n := ⟨n - 1, by omega⟩
          have hieq : i = last := Fin.ext (by dsimp [last]; omega)
          have hjlast : j < last := hieq ▸ hji
          suffices h : A last j * A z z - A last z * A z j = 0 by
            rw [← hieq] at h
            exact h
          by_cases hjz : j = z
          · rw [hjz]
            exact sub_self _
          · have hzj : z < j := Fin.lt_def.2 (by
              have hjne : (j : ℕ) ≠ 0 := fun h => hjz (Fin.ext h)
              dsimp [z]; omega)
            have hzl : z < last := lt_trans hzj hjlast
            let α : Finset (Fin n) := {z, last}
            let β : Finset (Fin n) := {z, j}
            have hα : α.card = 2 := Finset.card_pair hzl.ne
            have hβ : β.card = 2 := Finset.card_pair hzj.ne
            have hαc : αᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hα]
            have hβc : βᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hβ]
            let eαc := αᶜ.orderEmbOfFin hαc
            let eβc := βᶜ.orderEmbOfFin hβc
            let M : Matrix (Fin (n - 2)) (Fin (n - 2)) K := (A⁻¹).submatrix eβc eαc
            have hl_compl : last ∈ βᶜ := by
              simp only [β, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
              exact fun h => h.elim (fun heq => hzl.ne heq.symm) (fun heq => hjlast.ne heq.symm)
            have himg := Finset.image_orderEmbOfFin_univ βᶜ hβc
            rw [← himg, Finset.mem_image] at hl_compl
            obtain ⟨r_last, _, hr_last⟩ := hl_compl
            have hrow : ∀ c : Fin (n - 2), M r_last c = 0 := by
              intro c
              change A⁻¹ (eβc r_last) (eαc c) = 0
              rw [hr_last]
              have hcmem := Finset.orderEmbOfFin_mem αᶜ hαc c
              have hcz : eαc c ≠ z := fun h => by rw [h] at hcmem; simp [α] at hcmem
              have hcl : eαc c ≠ last := fun h => by rw [h] at hcmem; simp [α] at hcmem
              refine hB.eq_zero_of_other hcl.symm ?_ ?_
              · have hc_lt : (eαc c : ℕ) < n := (eαc c).isLt
                dsimp [last]
                omega
              · rintro ⟨_, hcz0⟩
                exact hcz (Fin.ext hcz0)
            have hMdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero r_last hrow
            have hAdet : (A.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det = 0 := by
              rw [det_submatrix_eq_inv_compl A hA hα hβ]
              change _ * M.det = 0
              rw [hMdet, mul_zero]
            rw [det_submatrix_pair_eq A hzl hzj hα hβ] at hAdet
            linear_combination hAdet

end MainTheorem

section Example212

/-- Explicit $3 \times 3$ nonsingular full inverse cyclic matrix. -/
def example212MatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 : ℝ), -1, -1], ![-2, 1, 1], ![2, -2, -1]]

/-- Definitional unfolding of `example212MatrixA`. -/
theorem example212MatrixA_def :
    example212MatrixA = Matrix.of ![![(1 : ℝ), -1, -1], ![-2, 1, 1], ![2, -2, -1]] := rfl

/-- Explicit inverse of `example212MatrixA`, which is a bdsw matrix. -/
def example212MatrixB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-1 : ℝ), -1, 0], ![0, -1, -1], ![-2, 0, 1]]

/-- Definitional unfolding of `example212MatrixB`. -/
theorem example212MatrixB_def :
    example212MatrixB = Matrix.of ![![(-1 : ℝ), -1, 0], ![0, -1, -1], ![-2, 0, 1]] := rfl

/-- `example212MatrixA * example212MatrixB = 1`. -/
theorem example212MatrixA_mul_B : example212MatrixA * example212MatrixB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, example212MatrixA, example212MatrixB] <;>
    norm_num

/-- `example212MatrixB * example212MatrixA = 1`. -/
theorem example212MatrixB_mul_A : example212MatrixB * example212MatrixA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, example212MatrixA, example212MatrixB] <;>
    norm_num

/-- `example212MatrixA` is nonsingular. -/
theorem isUnit_example212MatrixA : IsUnit example212MatrixA :=
  ⟨⟨example212MatrixA, example212MatrixB, example212MatrixA_mul_B, example212MatrixB_mul_A⟩, rfl⟩

/-- `example212MatrixA⁻¹ = example212MatrixB`. -/
theorem example212MatrixA_inv_eq : example212MatrixA⁻¹ = example212MatrixB :=
  Matrix.inv_eq_right_inv example212MatrixA_mul_B

/-- `example212MatrixA` is a full matrix. -/
theorem isFullMatrix_example212MatrixA : IsFullMatrix example212MatrixA := by
  rw [isFullMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example212MatrixA]

/-- `example212MatrixA` has the inverse cyclic property. -/
theorem isInverseCyclic_example212MatrixA : IsInverseCyclic example212MatrixA := by
  rw [isInverseCyclic_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [example212MatrixA]
  · intro i k j hik hkj
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      first
      | exact absurd hik (by decide)
      | exact absurd hkj (by decide)
      | simp [example212MatrixA]
  · intro i j hji hi
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hji (by decide)
      | exact absurd hi (by decide)
      | (simp [example212MatrixA]; norm_num)
  · intro i j hji hi
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hji (by decide)
      | exact absurd hi (by decide)
      | simp [example212MatrixA]

/-- `example212MatrixA⁻¹` is a bdsw matrix. -/
theorem isBdsw_example212MatrixA_inv : IsBdsw example212MatrixA⁻¹ :=
  (isFullMatrix_and_isInverseCyclic_iff_isBdsw_inv isUnit_example212MatrixA).mp
    ⟨isFullMatrix_example212MatrixA, isInverseCyclic_example212MatrixA⟩

/-- Explicit $3 \times 3$ nonsingular full matrix differing from `example212MatrixA` at entry
`(2, 1)` (in 0-based indexing) that is not inverse cyclic. -/
def example212MatrixC : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 : ℝ), -1, -1], ![-2, 1, 1], ![2, 2, -1]]

/-- Definitional unfolding of `example212MatrixC`. -/
theorem example212MatrixC_def :
    example212MatrixC = Matrix.of ![![(1 : ℝ), -1, -1], ![-2, 1, 1], ![2, 2, -1]] := rfl

/-- Explicit inverse of `example212MatrixC`. -/
noncomputable def example212MatrixCInv : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of ![![(-3 : ℝ), -3, 0], ![0, 1, 1], ![-6, -4, -1]]

/-- Definitional unfolding of `example212MatrixCInv`. -/
theorem example212MatrixCInv_def :
    example212MatrixCInv =
      (1 / 3 : ℝ) • Matrix.of ![![(-3 : ℝ), -3, 0], ![0, 1, 1], ![-6, -4, -1]] := rfl

/-- `example212MatrixC * example212MatrixCInv = 1`. -/
theorem example212MatrixC_mul_inv : example212MatrixC * example212MatrixCInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, example212MatrixC, example212MatrixCInv] <;>
    norm_num

/-- `example212MatrixCInv * example212MatrixC = 1`. -/
theorem example212MatrixCInv_mul : example212MatrixCInv * example212MatrixC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, example212MatrixC, example212MatrixCInv] <;>
    norm_num

/-- `example212MatrixC` is nonsingular. -/
theorem isUnit_example212MatrixC : IsUnit example212MatrixC :=
  ⟨⟨example212MatrixC, example212MatrixCInv, example212MatrixC_mul_inv,
    example212MatrixCInv_mul⟩, rfl⟩

/-- `example212MatrixC⁻¹ = example212MatrixCInv`. -/
theorem example212MatrixC_inv_eq : example212MatrixC⁻¹ = example212MatrixCInv :=
  Matrix.inv_eq_right_inv example212MatrixC_mul_inv

/-- `example212MatrixC` does not have the inverse cyclic property. -/
theorem not_isInverseCyclic_example212MatrixC : ¬ IsInverseCyclic example212MatrixC := by
  intro h
  have heq := h.last_row_eq (i := (2 : Fin 3)) (j := (1 : Fin 3)) (by decide) rfl
  simp [example212MatrixC] at heq
  norm_num at heq

/-- `example212MatrixC⁻¹` is not a bdsw matrix. -/
theorem not_isBdsw_example212MatrixC_inv : ¬ IsBdsw example212MatrixC⁻¹ := by
  rw [example212MatrixC_inv_eq]
  intro h
  have hzero := h.eq_zero_of_other (i := (2 : Fin 3)) (j := (1 : Fin 3))
    (by decide) (by decide) (by decide)
  simp [example212MatrixCInv] at hzero

end Example212

section Remark213

/-- For a nonsingular inverse cyclic matrix `A` of order `2 ≤ n`, the product `A i i * A⁻¹ i i`
equals `diagProd A / (diagProd A - cyclicProd A)` independently of `i`. -/
theorem IsInverseCyclic.self_mul_inv_self_eq {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hu : IsUnit A) (hA : IsInverseCyclic A) (i : Fin n) :
    A i i * A⁻¹ i i = diagProd A / (diagProd A - cyclicProd A) := by
  rw [inv_eq_cyclicInvMatrix hn hu hA, cyclicInvMatrix_apply_self]
  have hdiag_erase : A i i * ∏ k ∈ Finset.univ.erase i, A k k = diagProd A := by
    rw [diagProd_def]
    exact Finset.mul_prod_erase Finset.univ (fun k => A k k) (Finset.mem_univ i)
  rw [mul_div_assoc', hdiag_erase]

/-- Consecutive diagonal entries of `A` and `A⁻¹` have equal products for any nonsingular
inverse cyclic matrix `A` of order `2 ≤ n`. -/
theorem IsInverseCyclic.self_mul_inv_self_eq_succ {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hu : IsUnit A) (hA : IsInverseCyclic A) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    A i i * A⁻¹ i i =
      A ⟨(i : ℕ) + 1, hi⟩ ⟨(i : ℕ) + 1, hi⟩ * A⁻¹ ⟨(i : ℕ) + 1, hi⟩ ⟨(i : ℕ) + 1, hi⟩ := by
  rw [hA.self_mul_inv_self_eq hn hu i, hA.self_mul_inv_self_eq hn hu ⟨(i : ℕ) + 1, hi⟩]

end Remark213

end Papers.arxiv_2412_00003

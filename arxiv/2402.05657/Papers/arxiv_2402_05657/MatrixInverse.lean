module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05657.ParikhMatrix
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

/-!
# Inverses of $q$-Parikh Matrices and $q$-Binomial Identities (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms reversal symmetries, explicit inverse formulas
for $q$-Parikh matrices
induced by words without adjacent equal letters (`z.IsChain (· ≠ ·)`), the consecutive-block
obstruction remark, and the resulting $q$-binomial polynomial identities, following Renard, Rigo,
and Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*,
`arXiv:2402.05657`).

Note that `Matrix.antitranspose` ($A^{\angle}_{i,j} = A_{n-1-j,\, n-1-i}$) and its basic API
(`Matrix.antitranspose_apply`, `Matrix.antitranspose_antitranspose`, `Matrix.antitranspose_mul`)
are imported from `TauCeti.LinearAlgebra.Matrix.Antitranspose`.

## Main declarations

- `Papers.arxiv_2402_05657.signMatrix`, `Papers.arxiv_2402_05657.signMatrix_def`,
  `Papers.arxiv_2402_05657.signMatrix_apply`: checkerboard sign matrix $((-1)^{i+j})_{i,j}$.
- `Papers.arxiv_2402_05657.toLaurent_parikhMatrixInt_reverse`: reversal symmetry of $q$-Parikh
  matrices in $\mathbb{Z}[T; T^{-1}]$, plus the worked example matrices for $z = 123$ and
  $u = 23112311$.
- `Papers.arxiv_2402_05657.AdjDistinct`, `Papers.arxiv_2402_05657.isChain_ne_iff_adjDistinct`,
  `Papers.arxiv_2402_05657.elemMatrixInvOver`, `Papers.arxiv_2402_05657.inv_elemMatrixOver`,
  `Papers.arxiv_2402_05657.inv_elemMatrixInt`: adjacent-distinctness predicate and elementary
  matrix
  inverses.
- `Papers.arxiv_2402_05657.inv_parikhMatrixInt_eq_sign_antitranspose`,
  `Papers.arxiv_2402_05657.inv_parikhMatrixInt_apply`,
  `Papers.arxiv_2402_05657.inv_parikhMatrixInt_apply_of_lt`,
  `Papers.arxiv_2402_05657.inv_parikhMatrixInt_apply_diag`,
  `Papers.arxiv_2402_05657.toLaurent_inv_parikhMatrixInt_apply_of_lt`: explicit inverse formulas
  for
  $\mathcal{P}_z(u)^{-1}$ via antitranspose and $1/q$ reversal.
- `Papers.arxiv_2402_05657.inv_elemMatrixInt_replicate`,
  `Papers.arxiv_2402_05657.inv_elemMatrixInt_replicate_three`,
  `Papers.arxiv_2402_05657.not_inv_parikhMatrixInt_without_isChain`: block inverse for consecutive
  equal letters and counterexample for $z = [a, a]$.
- `Papers.arxiv_2402_05657.wordSplits`,
  `Papers.arxiv_2402_05657.pro_general_relation2_repaired`,
  `Papers.arxiv_2402_05657.pro_general_relation2_splits`,
  `Papers.arxiv_2402_05657.pro_general_relation2_false_of_nil`,
  `Papers.arxiv_2402_05657.eq_firstrel1`, `Papers.arxiv_2402_05657.not_eq_firstrel1_of_eq`,
  `Papers.arxiv_2402_05657.cor_easy`: general and low-order $q$-binomial polynomial relations.

## Source correspondence

- `parikh.tex`:
  - Section 2.1 (Theorem 2.10, lines 365–431):
    `AdjDistinct`, `isChain_ne_iff_adjDistinct`, `elemMatrixInvOver`, `inv_elemMatrixOver`,
    `inv_elemMatrixInt`, `inv_parikhMatrixInt_apply_of_lt`, `inv_parikhMatrixInt_apply_diag`,
    `toLaurent_inv_parikhMatrixInt_apply_of_lt`.
  - Section 2.1 (Remark 2.11, lines 433–453):
    `inv_elemMatrixInt_replicate`, `inv_elemMatrixInt_replicate_three`,
    `not_inv_parikhMatrixInt_without_isChain`.
  - Section 2.2 (Proposition 2.13, lines 457, 469–503):
    `Matrix.antitranspose` (from `TauCeti.LinearAlgebra.Matrix.Antitranspose`),
    `toLaurent_parikhMatrixInt_reverse`, `parikhMatrix_example_reverse`,
    `parikhMatrix_reverse_example`.
  - Section 2.2 (Theorem 2.14, lines 506–516):
    `signMatrix`, `inv_parikhMatrixOver_eq_sign_antitranspose`,
    `inv_parikhMatrixInt_eq_sign_antitranspose`, `inv_parikhMatrixInt_apply`.
  - Section 2.3 (Eq. (5), Corollary 2.15, Proposition 2.16,
    lines 520–583): `eq_firstrel1`, `not_eq_firstrel1_of_eq`, `cor_easy`, `wordSplits`,
    `pro_general_relation2_repaired`, `pro_general_relation2_splits`,
    `pro_general_relation2_false_of_nil`, `pro_general_relation2_false_of_nil_bool`.

## Formalization Notes

- **Empty-word boundary in Proposition 2.16 (lines 541–548)**: the
  statement omits the hypothesis $z \ne \varepsilon$. For $z = \varepsilon$, the
  adjacent-distinctness hypothesis holds vacuously, while the single $i = 0$ summand equals
  $1 \ne 0$ for every word $u$ (`pro_general_relation2_false_of_nil`,
  `pro_general_relation2_false_of_nil_bool`); adding `z ≠ []` repairs the proposition
  (`pro_general_relation2_repaired`, `pro_general_relation2_splits`). See
  `README.md#formalization-notes`.
- **Typo in example (line 483)**: `parikh.tex` prints `$z = 23112311$ and $z = 123$` instead of
  `$u = 23112311$ and $z = 123$`; the displayed matrices match $u = 23112311$ and $z = 123$
  (`parikhMatrix_example_reverse`, `parikhMatrix_reverse_example`).
-/

public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Matrix Polynomial

/-! ### Checkerboard sign matrix and antitranspose helpers -/

section SignMatrix

/-- Checkerboard sign matrix $((-1)^{i+j})_{i,j}$ of size $n \times n$ over a ring $R$. -/
def signMatrix (n : ℕ) {R : Type*} [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (-1 : R) ^ ((i : ℕ) + (j : ℕ))

/-- Definitional unfolding of `signMatrix`. -/
lemma signMatrix_def (n : ℕ) {R : Type*} [Ring R] :
    signMatrix n (R := R) = Matrix.of fun i j : Fin n ↦ (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by rfl

@[simp, grind =] lemma signMatrix_apply (n : ℕ) {R : Type*} [Ring R] (i j : Fin n) :
    signMatrix n (R := R) i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by rfl

private lemma neg_one_pow_add_self_mul_two {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma signMatrix_hadamard_one (n : ℕ) {R : Type*} [Ring R] :
    signMatrix n ⊙ (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [Matrix.hadamard_apply, signMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, ← two_mul, ← zero_add (2 * (i : ℕ)),
      neg_one_pow_add_self_mul_two, pow_zero]
  · rw [Matrix.one_apply_ne hij, mul_zero]

private lemma signMatrix_hadamard_mul (n : ℕ) {R : Type*} [Ring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    signMatrix n ⊙ (A * B) = (signMatrix n ⊙ A) * (signMatrix n ⊙ B) := by
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, signMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : R) ^ ((i : ℕ) + (k : ℕ)) * (-1 : R) ^ ((k : ℕ) + (j : ℕ)) =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by
    rw [← pow_add, show (i : ℕ) + (k : ℕ) + ((k : ℕ) + (j : ℕ)) =
        ((i : ℕ) + (j : ℕ)) + 2 * (k : ℕ) by omega,
      neg_one_pow_add_self_mul_two]
  have hcomm : (-1 : R) ^ ((k : ℕ) + (j : ℕ)) * A i k =
      A i k * (-1 : R) ^ ((k : ℕ) + (j : ℕ)) :=
    ((Commute.neg_one_left (A i k)).pow_left ((k : ℕ) + (j : ℕ))).eq
  rw [← hsign, mul_assoc, ← mul_assoc ((-1 : R) ^ ((k : ℕ) + (j : ℕ))) (A i k) (B k j),
    hcomm, mul_assoc, ← mul_assoc]

end SignMatrix

/-! ### Reversal symmetry and concrete example -/

section ReversalSymmetry

private lemma reverse_drop_take {α : Type*} (z : List α) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ z.length) :
    (z.reverse.drop (z.length - j)).take (j - i) = ((z.drop i).take (j - i)).reverse := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp [List.length_take, List.length_drop]; omega
  · have hk : k < j - i := by
      simp only [List.length_take, List.length_drop, List.length_reverse] at hk₁
      omega
    rw [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.getElem_reverse,
      List.getElem_take, List.getElem_drop]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega

private lemma rev_cast_lt_rev_cast_iff {n m : ℕ} (h : n = m) (i j : Fin n) :
    j.rev.cast h < i.rev.cast h ↔ i < j := by
  change (j.rev : ℕ) < (i.rev : ℕ) ↔ (i : ℕ) < (j : ℕ)
  exact Fin.rev_lt_rev

private lemma rev_cast_eq_rev_cast_iff {n m : ℕ} (h : n = m) (i j : Fin n) :
    j.rev.cast h = i.rev.cast h ↔ i = j := by
  constructor
  · intro heq
    exact Fin.rev_inj.mp (Fin.ext (by simpa using congrArg Fin.val heq)).symm
  · rintro rfl; rfl

/-- Reversal symmetry for $q$-Parikh matrices: for all words $z, u$ and all
indices $i, j$,
$(\mathcal{P}_z(\widetilde{u}))_{i,j} =
  q^{(j-i)(|u|-1)} \cdot (\mathcal{P}_{\widetilde{z}}(u))_{|z|-j,\, |z|-i}(1/q)$
in $\mathbb{Z}[T; T^{-1}]$. -/
theorem toLaurent_parikhMatrixInt_reverse {α : Type*} [DecidableEq α] (z u : List α)
    (i j : Fin (z.length + 1)) :
    Polynomial.toLaurent (parikhMatrixInt z u.reverse i j) =
      LaurentPolynomial.T (((j : ℤ) - (i : ℤ)) * ((u.length : ℤ) - 1)) *
        (parikhMatrixInt z.reverse u (j.rev.cast (by simp))
          (i.rev.cast (by simp))).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hj_le : (j : ℕ) ≤ z.length := Nat.lt_succ_iff.mp j.isLt
    let r := (j : ℕ) - (i : ℕ)
    have hrev_lt : (j.rev.cast (by simp) : Fin (z.reverse.length + 1)) <
        i.rev.cast (by simp) := (rev_cast_lt_rev_cast_iff _ i j).mpr hij
    have hsub_rev : (i.rev.cast (by simp) : Fin (z.reverse.length + 1)).val -
        (j.rev.cast (by simp) : Fin (z.reverse.length + 1)).val = r := by
      simp only [Fin.val_cast, Fin.val_rev, r]
      omega
    have hrev_j : (j.rev.cast (by simp) : Fin (z.reverse.length + 1)).val = z.length - (j : ℕ) := by
      simp only [Fin.val_cast, Fin.val_rev]; omega
    let v := (z.drop (i : ℕ)).take r
    have hv_len : v.length = r := by simp [v, List.length_take, List.length_drop]; omega
    have hsubword : (z.reverse.drop (j.rev.cast (by simp) :
        Fin (z.reverse.length + 1)).val).take r = v.reverse := by
      rw [hrev_j]
      exact reverse_drop_take z hij_nat.le hj_le
    rw [parikhMatrixInt_apply_of_lt z u.reverse hij,
      parikhMatrixInt_apply_of_lt z.reverse u hrev_lt, hsub_rev, hsubword]
    have hhom : (Polynomial.X ^ triNat (r - 1) * qBinomialInt u v.reverse).eval₂
          (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (LaurentPolynomial.T (-1)) =
        LaurentPolynomial.T (-(triNat (r - 1) : ℤ)) * qBinomialInvEval u v.reverse := by
      change (Polynomial.eval₂RingHom (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹])
          (LaurentPolynomial.T (-1))) (Polynomial.X ^ triNat (r - 1) * qBinomialInt u v.reverse) = _
      rw [map_mul, map_pow, qBinomialInvEval_def]
      change (Polynomial.eval₂ (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹])
          (LaurentPolynomial.T (-1)) Polynomial.X) ^ triNat (r - 1) *
          ((qBinomialInt u v.reverse).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))) = _
      rw [Polynomial.eval₂_X, LaurentPolynomial.T_pow, mul_neg_one]
    rw [hhom, map_mul, Polynomial.toLaurent_X_pow]
    have hrev_q := toLaurent_qBinomialInt_eq_mul_invEval_reverse u.reverse v
    rw [List.length_reverse, List.reverse_reverse, hv_len] at hrev_q
    rw [← hrev_q, ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    have htri : (2 * triNat (r - 1) + r : ℤ) = (r : ℤ) ^ 2 := by
      exact_mod_cast two_mul_triNat_sub_one_add r
    have hr_int : (j : ℤ) - (i : ℤ) = (r : ℤ) := by dsimp [r]; omega
    have hexp : (triNat (r - 1) : ℤ) + (r : ℤ) * ((u.length : ℤ) - r) =
        ((j : ℤ) - (i : ℤ)) * ((u.length : ℤ) - 1) + -(triNat (r - 1) : ℤ) := by
      rw [hr_int]
      calc (triNat (r - 1) : ℤ) + (r : ℤ) * ((u.length : ℤ) - r)
          = (r : ℤ) * (u.length : ℤ) - ((r : ℤ) ^ 2 - (triNat (r - 1) : ℤ)) := by ring
        _ = (r : ℤ) * (u.length : ℤ) -
              ((2 * triNat (r - 1) + r : ℤ) - (triNat (r - 1) : ℤ)) := by rw [← htri]
        _ = (r : ℤ) * ((u.length : ℤ) - 1) + -(triNat (r - 1) : ℤ) := by ring
    rw [hexp]
  · simp only [parikhMatrixInt_def, parikhMatrixOver_apply_diag, sub_self, zero_mul,
      LaurentPolynomial.T_zero, Polynomial.eval₂_one, map_one, mul_one]
  · have hrev_lt : (i.rev.cast (by simp) : Fin (z.reverse.length + 1)) <
        j.rev.cast (by simp) := (rev_cast_lt_rev_cast_iff _ j i).mpr hji
    simp only [parikhMatrixInt_def, parikhMatrixOver_apply_of_lt _ _ _ hji,
      parikhMatrixOver_apply_of_lt _ _ _ hrev_lt, map_zero, Polynomial.eval₂_zero, mul_zero]

/-- Explicit $4 \times 4$ computation of $\mathcal{P}_{123}(\widetilde{23112311})$. -/
theorem parikhMatrix_example_reverse :
    parikhMatrix ([1, 2, 3] : List ℕ) ([2, 3, 1, 1, 2, 3, 1, 1] : List ℕ).reverse =
      Matrix.of fun i j : Fin 4 ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
        | 0, 1 => Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 3 + Polynomial.X ^ 2
        | 0, 2 => Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 7 +
            Polynomial.X ^ 6 + Polynomial.X ^ 3 + Polynomial.X ^ 2
        | 0, 3 => Polynomial.X ^ 12 + Polynomial.X ^ 11
        | 1, 2 => Polynomial.X ^ 4 + 1
        | 1, 3 => Polynomial.X ^ 5
        | 2, 3 => Polynomial.X ^ 5 + Polynomial.X
        | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [parikhMatrix_apply_of_lt _ _ hij]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (simp only [Nat.reduceSub, Nat.reduceAdd, List.reverse_cons, List.reverse_nil,
             List.nil_append, List.cons_append, List.drop_zero, List.drop_succ_cons,
             List.take_zero, List.take_succ_cons, triNat_def, Nat.mul_one, Nat.reduceMul,
             Nat.reduceDiv, pow_zero, one_mul, qBinomial_cons_cons, qBinomial_nil_right,
             qBinomial_nil_cons]
           norm_num [qBinomial_cons_cons]; first | done | ring)
  · rw [parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

/-- Explicit $4 \times 4$ computation of $\mathcal{P}_{321}(23112311)$. -/
theorem parikhMatrix_reverse_example :
    parikhMatrix ([3, 2, 1] : List ℕ) ([2, 3, 1, 1, 2, 3, 1, 1] : List ℕ) =
      Matrix.of fun i j : Fin 4 ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
        | 0, 1 => Polynomial.X ^ 6 + Polynomial.X ^ 2
        | 0, 2 => Polynomial.X ^ 9
        | 0, 3 => Polynomial.X ^ 10 + Polynomial.X ^ 9
        | 1, 2 => Polynomial.X ^ 7 + Polynomial.X ^ 3
        | 1, 3 => Polynomial.X ^ 12 + Polynomial.X ^ 11 + Polynomial.X ^ 8 +
            Polynomial.X ^ 7 + Polynomial.X ^ 4 + Polynomial.X ^ 3
        | 2, 3 => Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X + 1
        | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [parikhMatrix_apply_of_lt _ _ hij]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (simp only [Nat.reduceSub, Nat.reduceAdd, List.drop_zero, List.drop_succ_cons,
             List.take_zero, List.take_succ_cons, triNat_def, Nat.mul_one, Nat.reduceMul,
             Nat.reduceDiv, pow_zero, one_mul, qBinomial_cons_cons, qBinomial_nil_right,
             qBinomial_nil_cons]
           norm_num [qBinomial_cons_cons]; first | done | ring)
  · rw [parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

end ReversalSymmetry

/-! ### Adjacent distinctness and inverses (`thm:inverse2`, `thm:reverse`, `rem:no_aa`) -/

section AdjDistinctSection

/-- Predicate expressing that no two consecutive letters of a word $z$ are equal:
$z_i \neq z_{i+1}$ for all $i + 1 < |z|$. -/
def AdjDistinct {α : Type*} (z : List α) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < z.length) → z[i] ≠ z[i + 1]

/-- Definitional unfolding of `AdjDistinct`. -/
lemma adjDistinct_def {α : Type*} (z : List α) :
    AdjDistinct z ↔ ∀ i : ℕ, (hi : i + 1 < z.length) → z[i] ≠ z[i + 1] := by rfl

/-- Equivalence between `z.IsChain (· ≠ ·)` and `AdjDistinct z`. -/
lemma isChain_ne_iff_adjDistinct {α : Type*} (z : List α) :
    z.IsChain (· ≠ ·) ↔ AdjDistinct z := by
  simpa [AdjDistinct] using List.isChain_iff_getElem (R := (· ≠ ·)) (l := z)

end AdjDistinctSection

private def revCongr {α : Type*} (z : List α) : Fin (z.reverse.length + 1) ≃ Fin (z.length + 1) :=
  finCongr (congrArg (· + 1) z.length_reverse)

private lemma reindex_revCongr_one {α R : Type*} [Semiring R] (z : List α) :
    (1 : Matrix (Fin (z.reverse.length + 1)) (Fin (z.reverse.length + 1)) R).reindex
        (revCongr z) (revCongr z) = 1 := by
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : (revCongr z).symm r ≠ (revCongr z).symm c := fun h ↦
      hrc ((revCongr z).symm.injective h)
    simp [Matrix.one_apply_ne hrc, Matrix.one_apply_ne hne]

private lemma reindex_revCongr_mul {α R : Type*} [Semiring R] (z : List α)
    (A B : Matrix (Fin (z.reverse.length + 1)) (Fin (z.reverse.length + 1)) R) :
    (A * B).reindex (revCongr z) (revCongr z) =
      A.reindex (revCongr z) (revCongr z) * B.reindex (revCongr z) (revCongr z) :=
  (Matrix.submatrix_mul_equiv A B (revCongr z).symm (revCongr z).symm (revCongr z).symm).symm

section Inverses

variable {α : Type*} [DecidableEq α]

/-- Explicit inverse candidate for the elementary matrix $\mathcal{M}_{d,j}$ over a ring $R$:
$1$ on the diagonal, $-q^j$ at $(r, r+1)$ whenever $z_r = d$, and $0$ elsewhere. -/
def elemMatrixInvOver {R : Type*} [Ring R] (q : R) (z : List α) (d : α) (j : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R :=
  Matrix.of fun r c : Fin (z.length + 1) ↦
    if r = c then 1
    else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then -(q ^ j) else 0

/-- Definitional unfolding of `elemMatrixInvOver`. -/
lemma elemMatrixInvOver_def {R : Type*} [Ring R] (q : R) (z : List α) (d : α) (j : ℕ) :
    elemMatrixInvOver q z d j = Matrix.of fun r c : Fin (z.length + 1) ↦
      if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then -(q ^ j) else 0 := by rfl

@[simp, grind =] lemma elemMatrixInvOver_apply {R : Type*} [Ring R]
    (q : R) (z : List α) (d : α) (j : ℕ) (r c : Fin (z.length + 1)) :
    elemMatrixInvOver q z d j r c = if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then -(q ^ j) else 0 := by rfl

private lemma elemMatrixOver_sub_one_sq {R : Type*} [Ring R] {z : List α}
    (hz : z.IsChain (· ≠ ·)) (q : R) (d : α) (j : ℕ) :
    (elemMatrixOver q z d j - 1) ^ 2 = 0 := by
  rw [sq]
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [Matrix.sub_apply, elemMatrixOver_apply]
  by_cases hrk : r = k
  · subst hrk; simp
  · by_cases hkc : k = c
    · subst hkc; simp
    · simp only [hrk, ↓reduceIte, Matrix.one_apply_ne hrk, sub_zero, hkc,
        Matrix.one_apply_ne hkc]
      split_ifs with h1 h2
      · exfalso
        have hr_lt : (r : ℕ) < z.length := by have := k.isLt; omega
        have hk_lt : (k : ℕ) < z.length := by have := c.isLt; omega
        have hlen : (r : ℕ) + 1 < z.length := by omega
        have hzr : z[(r : ℕ)] = d := by simpa [List.getElem?_eq_getElem hr_lt] using h1.2
        have hzk : z[(r : ℕ) + 1] = d := by
          have := h2.2
          rw [h1.1, List.getElem?_eq_getElem hlen] at this
          exact Option.some.inj this
        exact ((isChain_ne_iff_adjDistinct z).mp hz (r : ℕ) hlen) (hzr.trans hzk.symm)
      · simp
      · simp
      · simp

private lemma elemMatrixInvOver_eq_one_sub {R : Type*} [Ring R] (q : R) (z : List α) (d : α)
    (j : ℕ) :
    elemMatrixInvOver q z d j = 1 - (elemMatrixOver q z d j - 1) := by
  ext r c
  by_cases hrc : r = c
  · subst hrc; simp
  · simp only [elemMatrixInvOver_apply, hrc, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_ne hrc,
      elemMatrixOver_apply, zero_sub, sub_zero]
    split_ifs <;> simp

/-- Right inverse identity $\mathcal{M}_{d,j} \cdot \mathcal{M}_{d,j}^{-1} = I$ when
`z.IsChain (· ≠ ·)`. -/
lemma elemMatrixOver_mul_elemMatrixInvOver {R : Type*} [Ring R] {z : List α}
    (hz : z.IsChain (· ≠ ·)) (q : R) (d : α) (j : ℕ) :
    elemMatrixOver q z d j * elemMatrixInvOver q z d j = 1 := by
  let N := elemMatrixOver q z d j - 1
  have hM : elemMatrixOver q z d j = 1 + N := by simp [N]
  have hI : elemMatrixInvOver q z d j = 1 - N := elemMatrixInvOver_eq_one_sub q z d j
  calc elemMatrixOver q z d j * elemMatrixInvOver q z d j
      = (1 + N) * (1 - N) := by rw [hM, hI]
    _ = 1 + N - (N + N ^ 2) := by rw [mul_sub, mul_one, add_mul, one_mul, ← sq]
    _ = 1 := by rw [elemMatrixOver_sub_one_sq hz, add_zero, add_sub_cancel_right]

/-- Left inverse identity $\mathcal{M}_{d,j}^{-1} \cdot \mathcal{M}_{d,j} = I$ when
`z.IsChain (· ≠ ·)`. -/
lemma elemMatrixInvOver_mul_elemMatrixOver {R : Type*} [Ring R] {z : List α}
    (hz : z.IsChain (· ≠ ·)) (q : R) (d : α) (j : ℕ) :
    elemMatrixInvOver q z d j * elemMatrixOver q z d j = 1 := by
  let N := elemMatrixOver q z d j - 1
  have hM : elemMatrixOver q z d j = 1 + N := by simp [N]
  have hI : elemMatrixInvOver q z d j = 1 - N := elemMatrixInvOver_eq_one_sub q z d j
  calc elemMatrixInvOver q z d j * elemMatrixOver q z d j
      = (1 - N) * (1 + N) := by rw [hM, hI]
    _ = 1 - N + (N - N ^ 2) := by rw [mul_add, mul_one, sub_mul, one_mul, ← sq]
    _ = 1 := by rw [elemMatrixOver_sub_one_sq hz, sub_zero, sub_add_cancel]

/-- Explicit inverse of `elemMatrixOver q z d j` over a commutative ring when
`z.IsChain (· ≠ ·)`. -/
theorem inv_elemMatrixOver {R : Type*} [CommRing R] {z : List α} (hz : z.IsChain (· ≠ ·))
    (q : R) (d : α) (j : ℕ) :
    (elemMatrixOver q z d j)⁻¹ = elemMatrixInvOver q z d j :=
  Matrix.inv_eq_right_inv (elemMatrixOver_mul_elemMatrixInvOver hz q d j)

/-- Explicit inverse of `elemMatrixInt z d j` when `z.IsChain (· ≠ ·)`. -/
theorem inv_elemMatrixInt {z : List α} (hz : z.IsChain (· ≠ ·)) (d : α) (j : ℕ) :
    (elemMatrixInt z d j)⁻¹ = elemMatrixInvOver Polynomial.X z d j := by
  rw [elemMatrixInt_def, inv_elemMatrixOver hz]

private lemma antitranspose_elemMatrixOver_reverse {R : Type*} [Semiring R] (q : R) (z : List α)
    (d : α) (j : ℕ) :
    ((elemMatrixOver q z.reverse d j).reindex
        (revCongr z) (revCongr z)).antitranspose =
      elemMatrixOver q z d j := by
  ext r c
  rw [Matrix.antitranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change elemMatrixOver q z.reverse d j
      (c.rev.cast (congrArg (· + 1) z.length_reverse.symm))
      (r.rev.cast (congrArg (· + 1) z.length_reverse.symm)) =
    elemMatrixOver q z d j r c
  by_cases hrc : r = c
  · subst hrc; simp [elemMatrixOver_apply]
  · have hne' : (c.rev.cast (congrArg (· + 1) z.length_reverse.symm) :
        Fin (z.reverse.length + 1)) ≠
        r.rev.cast (congrArg (· + 1) z.length_reverse.symm) :=
      (rev_cast_eq_rev_cast_iff _ r c).not.mpr hrc
    simp only [elemMatrixOver_apply, hrc, ↓reduceIte, hne', Fin.val_cast, Fin.val_rev,
      Nat.succ_sub_succ_eq_sub]
    have hsucc : (z.length - (r : ℕ) = z.length - (c : ℕ) + 1) ↔
        ((c : ℕ) = (r : ℕ) + 1) := by
      have hr := r.isLt; have hc := c.isLt; omega
    by_cases hc : (c : ℕ) = (r : ℕ) + 1
    · have h1 : z.length - (r : ℕ) = z.length - (c : ℕ) + 1 := hsucc.mpr hc
      have hr_lt : (r : ℕ) < z.length := by have := c.isLt; omega
      have hidx : z.length - (c : ℕ) < z.reverse.length := by
        rw [List.length_reverse]; omega
      have hget : z.reverse[z.length - (c : ℕ)] = z[(r : ℕ)] := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hr_lt, hget]
      simp [h1, hc]
    · have h1 : z.length - (r : ℕ) ≠ z.length - (c : ℕ) + 1 := mt hsucc.mp hc
      simp [h1, hc]

private lemma signMatrix_hadamard_elemMatrixOver {R : Type*} [Ring R] (q : R) (z : List α)
    (d : α) (j : ℕ) :
    signMatrix (z.length + 1) ⊙ elemMatrixOver q z d j = elemMatrixInvOver q z d j := by
  ext r c
  rw [Matrix.hadamard_apply, signMatrix_apply, elemMatrixOver_apply, elemMatrixInvOver_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, mul_one]
    rw [← two_mul, ← zero_add (2 * (r : ℕ)), neg_one_pow_add_self_mul_two, pow_zero]
  · simp only [hrc, ↓reduceIte]
    split_ifs with hcond
    · rw [hcond.1, show (r : ℕ) + ((r : ℕ) + 1) = 1 + 2 * (r : ℕ) by omega,
        neg_one_pow_add_self_mul_two, pow_one, neg_one_mul]
    · simp

private lemma parikhMatrixOver_mul_sign_antitranspose {R : Type*} [CommRing R] {z : List α}
    (hz : z.IsChain (· ≠ ·)) (q : R) (u : List α) :
    parikhMatrixOver q z u *
        (signMatrix (z.length + 1) ⊙
          ((parikhMatrixOver q z.reverse u).reindex
            (revCongr z) (revCongr z)).antitranspose) = 1 := by
  induction u with
  | nil =>
    rw [parikhMatrixOver_nil, parikhMatrixOver_nil, reindex_revCongr_one,
      Matrix.antitranspose_one, signMatrix_hadamard_one, mul_one]
  | cons d w ih =>
    have hre : ((elemMatrixOver q z.reverse d w.length * parikhMatrixOver q z.reverse w).reindex
        (revCongr z) (revCongr z)).antitranspose =
        ((parikhMatrixOver q z.reverse w).reindex
          (revCongr z) (revCongr z)).antitranspose *
          ((elemMatrixOver q z.reverse d w.length).reindex
            (revCongr z) (revCongr z)).antitranspose := by
      rw [reindex_revCongr_mul, Matrix.antitranspose_mul]
    rw [parikhMatrixOver_cons, parikhMatrixOver_cons, hre,
      antitranspose_elemMatrixOver_reverse, signMatrix_hadamard_mul,
      signMatrix_hadamard_elemMatrixOver, Matrix.mul_assoc,
      ← Matrix.mul_assoc (parikhMatrixOver q z w) _ (elemMatrixInvOver q z d w.length),
      ih, Matrix.one_mul, elemMatrixOver_mul_elemMatrixInvOver hz]

/-- Antitranspose inverse theorem over any commutative ring $R$: when
`z.IsChain (· ≠ ·)`,
$\mathcal{P}_z(u)^{-1} = ((-1)^{i+j})_{i,j} \odot \mathcal{P}_{\widetilde{z}}(u)^{\angle}$. -/
theorem inv_parikhMatrixOver_eq_sign_antitranspose {R : Type*} [CommRing R] {z : List α}
    (hz : z.IsChain (· ≠ ·)) (q : R) (u : List α) :
    (parikhMatrixOver q z u)⁻¹ =
      signMatrix (z.length + 1) ⊙
        ((parikhMatrixOver q z.reverse u).reindex
          (finCongr (by simp)) (finCongr (by simp))).antitranspose :=
  Matrix.inv_eq_right_inv (parikhMatrixOver_mul_sign_antitranspose hz q u)

/-- Antitranspose inverse theorem over $\mathbb{Z}[q]$: when `z.IsChain (· ≠ ·)`,
$\mathcal{P}_z(u)^{-1} = ((-1)^{i+j})_{i,j} \odot \mathcal{P}_{\widetilde{z}}(u)^{\angle}$. -/
theorem inv_parikhMatrixInt_eq_sign_antitranspose {z : List α} (hz : z.IsChain (· ≠ ·))
    (u : List α) :
    (parikhMatrixInt z u)⁻¹ =
      signMatrix (z.length + 1) ⊙
        ((parikhMatrixInt z.reverse u).reindex
          (finCongr (by simp)) (finCongr (by simp))).antitranspose := by
  rw [parikhMatrixInt_def, parikhMatrixInt_def]
  exact inv_parikhMatrixOver_eq_sign_antitranspose hz Polynomial.X u

/-- Entrywise form of the antitranspose inverse formula: when `z.IsChain (· ≠ ·)`,
$(\mathcal{P}_z(u)^{-1})_{i,j} = (-1)^{i+j} (\mathcal{P}_{\widetilde{z}}(u))_{|z|-j,\,|z|-i}$. -/
theorem inv_parikhMatrixInt_apply {z : List α} (hz : z.IsChain (· ≠ ·)) (u : List α)
    (i j : Fin (z.length + 1)) :
    (parikhMatrixInt z u)⁻¹ i j =
      (-1 : Polynomial ℤ) ^ ((i : ℕ) + (j : ℕ)) *
        parikhMatrixInt z.reverse u (j.rev.cast (by simp)) (i.rev.cast (by simp)) := by
  rw [inv_parikhMatrixInt_eq_sign_antitranspose hz u, Matrix.hadamard_apply, signMatrix_apply,
    Matrix.antitranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- Strictly subdiagonal entries of $\mathcal{P}_z(u)^{-1}$ vanish when `z.IsChain (· ≠ ·)`. -/
theorem inv_parikhMatrixInt_apply_of_lt {z : List α} (hz : z.IsChain (· ≠ ·)) (u : List α)
    {i j : Fin (z.length + 1)} (hij : j < i) :
    (parikhMatrixInt z u)⁻¹ i j = 0 := by
  rw [inv_parikhMatrixInt_apply hz u i j, parikhMatrixInt_def,
    parikhMatrixOver_apply_of_lt _ _ _ ((rev_cast_lt_rev_cast_iff _ j i).mpr hij), mul_zero]

/-- Diagonal entries of $\mathcal{P}_z(u)^{-1}$ equal $1$ when `z.IsChain (· ≠ ·)`. -/
theorem inv_parikhMatrixInt_apply_diag {z : List α} (hz : z.IsChain (· ≠ ·)) (u : List α)
    (i : Fin (z.length + 1)) :
    (parikhMatrixInt z u)⁻¹ i i = 1 := by
  rw [inv_parikhMatrixInt_apply hz u i i, parikhMatrixInt_def, parikhMatrixOver_apply_diag,
    mul_one, ← two_mul, ← zero_add (2 * (i : ℕ)), neg_one_pow_add_self_mul_two, pow_zero]

/-- Strictly superdiagonal inverse formula: when `z.IsChain (· ≠ ·)`
and $i < j$, the Laurent image of $(\mathcal{P}_z(u)^{-1})_{i,j}$ equals
$(-1)^{i+j} q^{(j-i)(|u|-1)} \cdot (\mathcal{P}_z(\widetilde{u}))_{i,j}(1/q)$. -/
theorem toLaurent_inv_parikhMatrixInt_apply_of_lt {z : List α} (hz : z.IsChain (· ≠ ·))
    (u : List α) {i j : Fin (z.length + 1)} (hij : i < j) :
    Polynomial.toLaurent ((parikhMatrixInt z u)⁻¹ i j) =
      (-1 : LaurentPolynomial ℤ) ^ ((i : ℕ) + (j : ℕ)) *
        LaurentPolynomial.T (((j : ℤ) - (i : ℤ)) * ((u.length : ℤ) - 1)) *
          (parikhMatrixInt z u.reverse i j).eval₂
            LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
  rw [inv_parikhMatrixInt_apply hz u i j, map_mul, map_pow, map_neg, map_one]
  let i' : Fin (z.reverse.length + 1) := j.rev.cast (by simp)
  let j' : Fin (z.reverse.length + 1) := i.rev.cast (by simp)
  have hrev := toLaurent_parikhMatrixInt_reverse z.reverse u.reverse i' j'
  have hi'_val : (j'.rev.cast (by simp) : Fin (z.reverse.reverse.length + 1)).val = (i : ℕ) := by
    simp only [j', Fin.val_cast, Fin.val_rev, List.length_reverse]
    have hi_le : (i : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i.isLt
    omega
  have hj'_val : (i'.rev.cast (by simp) : Fin (z.reverse.reverse.length + 1)).val = (j : ℕ) := by
    simp only [i', Fin.val_cast, Fin.val_rev, List.length_reverse]
    have hj_le : (j : ℕ) ≤ z.length := Nat.lt_succ_iff.mp j.isLt
    omega
  have hij' : (j'.rev.cast (by simp) : Fin (z.reverse.reverse.length + 1)) <
      i'.rev.cast (by simp) := by
    rw [Fin.lt_def, hi'_val, hj'_val]; exact hij
  have hpar : parikhMatrixInt z.reverse.reverse u.reverse
      (j'.rev.cast (by simp)) (i'.rev.cast (by simp)) =
      parikhMatrixInt z u.reverse i j := by
    rw [parikhMatrixInt_apply_of_lt _ _ hij', parikhMatrixInt_apply_of_lt _ _ hij,
      hi'_val, hj'_val, List.reverse_reverse]
  have hij_diff : ((j' : ℤ) - (i' : ℤ)) = ((j : ℤ) - (i : ℤ)) := by
    simp only [i', j', Fin.val_cast, Fin.val_rev]
    have hi_le : (i : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i.isLt
    have hj_le : (j : ℕ) ≤ z.length := Nat.lt_succ_iff.mp j.isLt
    omega
  have hrev_entry : Polynomial.toLaurent (parikhMatrixInt z.reverse u i' j') =
      LaurentPolynomial.T (((j : ℤ) - (i : ℤ)) * ((u.length : ℤ) - 1)) *
        (parikhMatrixInt z u.reverse i j).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
    calc Polynomial.toLaurent (parikhMatrixInt z.reverse u i' j')
        = Polynomial.toLaurent (parikhMatrixInt z.reverse u.reverse.reverse i' j') := by
          rw [u.reverse_reverse]
      _ = LaurentPolynomial.T (((j' : ℤ) - (i' : ℤ)) * ((u.reverse.length : ℤ) - 1)) *
            (parikhMatrixInt z.reverse.reverse u.reverse
              (j'.rev.cast (by simp)) (i'.rev.cast (by simp))).eval₂
              LaurentPolynomial.C (LaurentPolynomial.T (-1)) := hrev
      _ = LaurentPolynomial.T (((j : ℤ) - (i : ℤ)) * ((u.length : ℤ) - 1)) *
            (parikhMatrixInt z u.reverse i j).eval₂
              LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
          rw [u.length_reverse, hij_diff, hpar]
  change (-1 : LaurentPolynomial ℤ) ^ ((i : ℕ) + (j : ℕ)) *
      Polynomial.toLaurent (parikhMatrixInt z.reverse u i' j') = _
  rw [hrev_entry, mul_assoc]

/-! ### Consecutive identical-letter blocks and counterexample -/

private lemma elemMatrixOver_mul_apply_left {R : Type*} [Semiring R] (q : R) (z : List α)
    (a : α) (k : ℕ) (M : Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R)
    (i j : Fin (z.length + 1)) :
    (elemMatrixOver q z a k * M) i j = M i j +
      if h : (i : ℕ) < z.length then
        if z[(i : ℕ)] = a then q ^ k * M ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ j else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < z.length
  · let i1 : Fin (z.length + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
    have hii1 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
    have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ∉ ({i, i1} : Finset (Fin (z.length + 1))) → elemMatrixOver q z a k i t * M t j = 0 := by
      intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hne2 : (t : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ ht.2 (Fin.ext h)
      simp [elemMatrixOver_apply, Ne.symm ht.1, hne2]
    rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) hrest, Finset.sum_pair hii1]
    simp only [hi, ↓reduceDIte, elemMatrixOver_diag, one_mul, elemMatrixOver_apply, hii1,
      ↓reduceIte, i1, List.getElem?_eq_getElem hi, Option.some.injEq, true_and]
    split_ifs <;> simp
  · have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ≠ i → elemMatrixOver q z a k i t * M t j = 0 := by
      intro t _ ht
      have hne2 : (t : ℕ) ≠ (i : ℕ) + 1 := by have := t.isLt; omega
      simp [elemMatrixOver_apply, Ne.symm ht, hne2]
    rw [Finset.sum_eq_single i hrest fun h ↦ absurd (Finset.mem_univ i) h]; simp [hi]

private lemma elemMatrixOver_replicate_mul_blockInv {R : Type*} [Ring R] (q : R)
    (t : ℕ) (d : α) (j : ℕ) :
    elemMatrixOver q (List.replicate t d) d j *
        (Matrix.of fun r c : Fin ((List.replicate t d).length + 1) ↦
          if c < r then 0 else (-q ^ j) ^ ((c : ℕ) - (r : ℕ))) = 1 := by
  ext r c
  rw [elemMatrixOver_mul_apply_left]
  rcases lt_trichotomy c r with hcr | hcr | hrc
  · split_ifs with hr hzd
    · simp only [Matrix.of_apply, hcr, ↓reduceIte, Matrix.one_apply_ne (ne_of_gt hcr)]
      have hlt : c < ⟨(r : ℕ) + 1, Nat.succ_lt_succ hr⟩ := Fin.lt_def.mpr (by simp; omega)
      simp [hlt]
    · simp [Matrix.of_apply, hcr, Matrix.one_apply_ne (ne_of_gt hcr)]
    · simp [Matrix.of_apply, hcr, Matrix.one_apply_ne (ne_of_gt hcr)]
  · rw [hcr]
    split_ifs with hr hzd
    · have hlt : r < ⟨(r : ℕ) + 1, Nat.succ_lt_succ hr⟩ := Fin.lt_def.mpr (by simp)
      simp [hlt]
    · simp
    · simp
  · have hr_lt : (r : ℕ) < (List.replicate t d).length := by
      have := hrc; have := c.isLt; simp only [List.length_replicate] at *; omega
    have hzd : (List.replicate t d)[(r : ℕ)] = d := by simp
    simp only [hr_lt, ↓reduceDIte, hzd, ↓reduceIte, Matrix.of_apply, not_lt.mpr hrc.le,
      Matrix.one_apply_ne hrc.ne]
    have hle : ¬ c < ⟨(r : ℕ) + 1, Nat.succ_lt_succ hr_lt⟩ := by
      have : (r : ℕ) < (c : ℕ) := hrc; exact not_lt.mpr (Fin.le_def.mpr (by simp; omega))
    simp only [hle, ↓reduceIte]
    have hpow : (c : ℕ) - (r : ℕ) = ((c : ℕ) - ((r : ℕ) + 1)) + 1 := by
      have : (r : ℕ) < (c : ℕ) := hrc; omega
    rw [hpow, pow_succ', neg_mul, neg_add_cancel]

/-- Explicit inverse of `elemMatrixOver q (List.replicate t d) d j` over a commutative ring:
when $z = d^t$ consists of $t$ consecutive identical letters $d$, the inverse has
entries $(-q^j)^{c - r}$ for $r \le c$. -/
theorem inv_elemMatrixOver_replicate {R : Type*} [CommRing R] (q : R) (t : ℕ) (d : α) (j : ℕ) :
    (elemMatrixOver q (List.replicate t d) d j)⁻¹ =
      Matrix.of fun r c : Fin ((List.replicate t d).length + 1) ↦
        if c < r then 0 else (-q ^ j) ^ ((c : ℕ) - (r : ℕ)) :=
  Matrix.inv_eq_right_inv (elemMatrixOver_replicate_mul_blockInv q t d j)

/-- Explicit inverse of `elemMatrixInt (List.replicate t d) d j`. -/
theorem inv_elemMatrixInt_replicate (t : ℕ) (d : α) (j : ℕ) :
    (elemMatrixInt (List.replicate t d) d j)⁻¹ =
      Matrix.of fun r c : Fin ((List.replicate t d).length + 1) ↦
        if c < r then 0 else (-Polynomial.X ^ j) ^ ((c : ℕ) - (r : ℕ)) := by
  rw [elemMatrixInt_def]; exact inv_elemMatrixOver_replicate Polynomial.X t d j

/-- Explicit $4 \times 4$ inverse block for three consecutive identical letters $z = [d, d, d]$. -/
theorem inv_elemMatrixInt_replicate_three (d : α) (j : ℕ) :
    (elemMatrixInt [d, d, d] d j)⁻¹ =
      Matrix.of fun r c : Fin 4 ↦
        match (r : ℕ), (c : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
        | 0, 1 | 1, 2 | 2, 3 => -Polynomial.X ^ j
        | 0, 2 | 1, 3 => Polynomial.X ^ (2 * j)
        | 0, 3 => -Polynomial.X ^ (3 * j)
        | _, _ => 0 := by
  have h1 : ∀ r c : Fin 4,
      (elemMatrixInt [d, d, d] d j)⁻¹ r c =
        if c < r then 0 else (-Polynomial.X ^ j) ^ ((c : ℕ) - (r : ℕ)) := by
    intro r c
    change (elemMatrixInt (List.replicate 3 d) d j)⁻¹ r c = _
    rw [inv_elemMatrixInt_replicate, Matrix.of_apply]
  refine Matrix.ext fun (r c : Fin 4) ↦ ?_
  rw [h1 r c, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.lt_def, Nat.reduceLT, Nat.not_lt_zero, ↓reduceIte, Nat.reduceSub,
      pow_zero, pow_one, pow_mul] <;>
    ring

/-- Counterexample showing the reversal and $1/q$ inverse formulas fail when adjacent letters of $z$
are equal: for $z = [\mathrm{true}, \mathrm{true}]$ and $u = [\mathrm{true}]$,
$(\mathcal{P}_z(u)^{-1})_{0,2} = 1$, whereas both the reversal and $1/q$ formulas give $0$. -/
theorem not_inv_parikhMatrixInt_without_isChain :
    ¬ ([true, true] : List Bool).IsChain (· ≠ ·) ∧
      (parikhMatrixInt [true, true] [true])⁻¹ 0 2 = 1 ∧
      (-1 : Polynomial ℤ) ^ ((0 : ℕ) + (2 : ℕ)) *
        parikhMatrixInt [true, true].reverse [true]
          ((2 : Fin 3).rev.cast (by simp)) ((0 : Fin 3).rev.cast (by simp)) = 0 ∧
      (parikhMatrixInt [true, true] [true])⁻¹ 0 2 ≠
        (-1 : Polynomial ℤ) ^ ((0 : ℕ) + (2 : ℕ)) *
          parikhMatrixInt [true, true].reverse [true]
            ((2 : Fin 3).rev.cast (by simp)) ((0 : Fin 3).rev.cast (by simp)) ∧
      Polynomial.toLaurent ((parikhMatrixInt [true, true] [true])⁻¹ 0 2) ≠
        (-1 : LaurentPolynomial ℤ) ^ ((0 : ℕ) + (2 : ℕ)) *
          LaurentPolynomial.T
            ((((2 : Fin 3) : ℤ) - ((0 : Fin 3) : ℤ)) *
              ((([true] : List Bool).length : ℤ) - 1)) *
            (parikhMatrixInt [true, true] ([true] : List Bool).reverse 0 2).eval₂
              LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
  have hnot : ¬ ([true, true] : List Bool).IsChain (· ≠ ·) := by simp
  have hpar_eq : parikhMatrixInt [true, true] [true] =
      elemMatrixOver Polynomial.X (List.replicate 2 true) true 0 := by
    rw [parikhMatrixInt_singleton, elemMatrixInt_def]
    rfl
  have hinv_eq : (parikhMatrixInt [true, true] [true])⁻¹ 0 2 = 1 := by
    rw [hpar_eq, inv_elemMatrixOver_replicate]
    simp [Matrix.of_apply]
  have hrev_eq : (-1 : Polynomial ℤ) ^ ((0 : ℕ) + (2 : ℕ)) *
      parikhMatrixInt [true, true].reverse [true]
        ((2 : Fin 3).rev.cast (by simp)) ((0 : Fin 3).rev.cast (by simp)) = 0 := by
    have hlt : ((2 : Fin 3).rev.cast (by simp) : Fin 3) <
        (0 : Fin 3).rev.cast (by simp) := by decide
    rw [parikhMatrixInt_apply_of_lt _ _ hlt]
    simp [qBinomialInt_def, qBinomial_eq_zero_of_length_lt]
  have hinv2_rhs : (parikhMatrixInt [true, true] ([true] : List Bool).reverse 0 2) = 0 := by
    rw [parikhMatrixInt_apply_of_lt _ _ (by decide : (0 : Fin 3) < 2)]
    simp [qBinomialInt_def, qBinomial_eq_zero_of_length_lt]
  refine ⟨hnot, hinv_eq, hrev_eq, ?_, ?_⟩
  · rw [hinv_eq, hrev_eq]
    exact one_ne_zero
  · rw [hinv_eq, hinv2_rhs]
    simp

end Inverses

/-! ### $q$-binomial polynomial identities (`pro:general_relation2`, `eq:firstrel1`, `cor:easy`) -/

section Identities

variable {α : Type*} [DecidableEq α]

private lemma parikhMatrixInt_zero_row (z u : List α) (i : Fin (z.length + 1)) :
    parikhMatrixInt z u 0 i =
      Polynomial.X ^ triNat ((i : ℕ) - 1) * qBinomialInt u (z.take (i : ℕ)) := by
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [parikhMatrixInt_def, parikhMatrixOver_apply_diag]
    simp
  · have hlt : (0 : Fin (z.length + 1)) < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero hi)
    rw [parikhMatrixInt_apply_of_lt z u hlt]
    simp

/-- Repaired general $q$-binomial relation: for every nonempty word $z$
with `z.IsChain (· ≠ ·)` and every word $u$,
$\sum_{i=0}^{|z|} (-1)^{|z|-i} q^{\mathsf{s}(i-1)+\mathsf{s}(|z|-i-1)}
  \binom{u}{z_{<i}}_q \binom{u}{\widetilde{z_{\ge i}}}_q = 0$. -/
theorem pro_general_relation2_repaired {z : List α} (hz_ne : z ≠ [])
    (hz : z.IsChain (· ≠ ·)) (u : List α) :
    (∑ i : Fin (z.length + 1),
      (-1 : Polynomial ℤ) ^ (z.length - (i : ℕ)) *
        Polynomial.X ^ (triNat ((i : ℕ) - 1) + triNat (z.length - (i : ℕ) - 1)) *
        qBinomialInt u (z.take (i : ℕ)) * qBinomialInt u (z.drop (i : ℕ)).reverse) = 0 := by
  let lastIdx : Fin (z.length + 1) := ⟨z.length, Nat.lt_succ_self z.length⟩
  have h0_lt_last : (0 : Fin (z.length + 1)) < lastIdx :=
    Fin.lt_def.mpr (List.length_pos_iff.mpr hz_ne)
  have hprod : (parikhMatrixInt z u * (parikhMatrixInt z u)⁻¹) 0 lastIdx = 0 := by
    rw [parikhMatrixInt_mul_inv z u, Matrix.one_apply_ne (ne_of_lt h0_lt_last)]
  rw [Matrix.mul_apply] at hprod
  rw [← hprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [parikhMatrixInt_zero_row z u i, inv_parikhMatrixInt_apply hz u i lastIdx]
  let i' : Fin (z.reverse.length + 1) := lastIdx.rev.cast (by simp)
  let j' : Fin (z.reverse.length + 1) := i.rev.cast (by simp)
  have hi'0 : i' = 0 := Fin.ext (by simp [i', lastIdx])
  have hj'_val : (j' : ℕ) = z.length - (i : ℕ) := by simp [j']
  change _ = Polynomial.X ^ triNat ((i : ℕ) - 1) * qBinomialInt u (z.take (i : ℕ)) *
      ((-1 : Polynomial ℤ) ^ ((i : ℕ) + z.length) *
        parikhMatrixInt z.reverse u i' j')
  rw [hi'0, parikhMatrixInt_zero_row z.reverse u j', hj'_val]
  have htake : z.reverse.take (z.length - (i : ℕ)) = (z.drop (i : ℕ)).reverse := by
    simpa [List.length_reverse] using (List.reverse_drop (i := (i : ℕ)) (l := z)).symm
  have hsign : (-1 : Polynomial ℤ) ^ (z.length - (i : ℕ)) =
      (-1 : Polynomial ℤ) ^ ((i : ℕ) + z.length) := by
    have hi_le : (i : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i.isLt
    rw [show (i : ℕ) + z.length = (z.length - (i : ℕ)) + 2 * (i : ℕ) by omega,
      neg_one_pow_add_self_mul_two]
  rw [htake, hsign, pow_add]
  ring

/-- Finset of all factorizations `(x, y)` of a word $z$ satisfying `x ++ y = z`. -/
def wordSplits (z : List α) : Finset (List α × List α) :=
  Finset.univ.image fun i : Fin (z.length + 1) ↦ (z.take (i : ℕ), z.drop (i : ℕ))

/-- Definitional unfolding of `wordSplits`. -/
lemma wordSplits_def (z : List α) :
    wordSplits z =
      Finset.univ.image fun i : Fin (z.length + 1) ↦ (z.take (i : ℕ), z.drop (i : ℕ)) := by rfl

@[simp, grind =] lemma mem_wordSplits {z : List α} {p : List α × List α} :
    p ∈ wordSplits z ↔ p.1 ++ p.2 = z := by
  simp only [wordSplits, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact List.take_append_drop _ _
  · intro h
    have hx_le : p.1.length ≤ z.length := by
      have := congrArg List.length h; rw [List.length_append] at this; omega
    refine ⟨⟨p.1.length, Nat.lt_succ_of_le hx_le⟩, Prod.ext ?_ ?_⟩
    · have := congrArg (List.take p.1.length) h
      simpa using this.symm
    · have := congrArg (List.drop p.1.length) h
      simpa using this.symm

/-- Word-factorization form of the alternating $q$-binomial relation: for every nonempty word $z$
with
`z.IsChain (· ≠ ·)` and every word $u$,
$\sum_{z = xy} (-1)^{|y|} q^{\mathsf{s}(|x|-1)+\mathsf{s}(|y|-1)}
  \binom{u}{x}_q \binom{u}{\widetilde{y}}_q = 0$. -/
theorem pro_general_relation2_splits {z : List α} (hz_ne : z ≠ [])
    (hz : z.IsChain (· ≠ ·)) (u : List α) :
    (∑ p ∈ wordSplits z,
      (-1 : Polynomial ℤ) ^ p.2.length *
        Polynomial.X ^ (triNat (p.1.length - 1) + triNat (p.2.length - 1)) *
        qBinomialInt u p.1 * qBinomialInt u p.2.reverse) = 0 := by
  rw [wordSplits_def, Finset.sum_image]
  · rw [← pro_general_relation2_repaired hz_ne hz u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i.isLt
    simp [List.length_take, List.length_drop, min_eq_left hi]
  · intro i₁ _ i₂ _ heq
    have hi₁ : (i₁ : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i₁.isLt
    have hi₂ : (i₂ : ℕ) ≤ z.length := Nat.lt_succ_iff.mp i₂.isLt
    have hlen := congrArg (fun p : List α × List α ↦ p.1.length) heq
    simp only [List.length_take, min_eq_left hi₁, min_eq_left hi₂] at hlen
    exact Fin.ext hlen

/-- Counterexample at $z = \varepsilon$: `([] : List α).IsChain (· ≠ ·)` holds, yet for every
word $u$ (including non-empty words such as `[false, true]`), the alternating sum over splits of
$z = \varepsilon$ evaluates to $1 \ne 0$. -/
theorem pro_general_relation2_false_of_nil (u : List α) :
    ([] : List α).IsChain (· ≠ ·) ∧
      (∑ i : Fin (([] : List α).length + 1),
        (-1 : Polynomial ℤ) ^ (([] : List α).length - (i : ℕ)) *
          Polynomial.X ^
            (triNat ((i : ℕ) - 1) + triNat (([] : List α).length - (i : ℕ) - 1)) *
          qBinomialInt u (([] : List α).take (i : ℕ)) *
          qBinomialInt u (([] : List α).drop (i : ℕ)).reverse) ≠ 0 := by
  refine ⟨List.isChain_nil, ?_⟩
  simp

/-- Concrete non-empty word instantiation of `pro_general_relation2_false_of_nil` on
`u = [false, true]`. -/
theorem pro_general_relation2_false_of_nil_bool :
    ([] : List Bool).IsChain (· ≠ ·) ∧
      (∑ i : Fin (([] : List Bool).length + 1),
        (-1 : Polynomial ℤ) ^ (([] : List Bool).length - (i : ℕ)) *
          Polynomial.X ^
            (triNat ((i : ℕ) - 1) + triNat (([] : List Bool).length - (i : ℕ) - 1)) *
          qBinomialInt [false, true] (([] : List Bool).take (i : ℕ)) *
          qBinomialInt [false, true] (([] : List Bool).drop (i : ℕ)).reverse) ≠ 0 :=
  pro_general_relation2_false_of_nil [false, true]

private lemma eq_of_map_natCast_eq {p q : Polynomial ℕ}
    (h : p.map (Nat.castRingHom ℤ) = q.map (Nat.castRingHom ℤ)) : p = q :=
  Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective h

/-- Two-letter $q$-binomial relation: for $a \neq b$ and any word $u$,
$q\left(\binom{u}{ab}_q + \binom{u}{ba}_q\right) = \binom{u}{a}_q \binom{u}{b}_q$. -/
theorem eq_firstrel1 {a b : α} (hab : a ≠ b) (u : List α) :
    Polynomial.X * (qBinomial u [a, b] + qBinomial u [b, a]) =
      qBinomial u [a] * qBinomial u [b] := by
  have hz : ([a, b] : List α).IsChain (· ≠ ·) := List.isChain_pair.mpr hab
  have hrel := pro_general_relation2_repaired (List.cons_ne_nil a [b]) hz u
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hrel
  rw [Fin.sum_univ_three] at hrel
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, tsub_zero, Nat.reduceSub, tsub_self,
    zero_tsub, triNat_zero, zero_add, add_zero, pow_zero, pow_one, one_mul, List.take_zero,
    List.take_succ_cons, List.take_nil, List.drop_zero, List.drop_succ_cons, List.drop_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    qBinomialInt_nil_right, mul_one, neg_one_sq, show triNat 1 = 1 from by rw [triNat_def]] at hrel
  have hint : (Polynomial.X * (qBinomial u [a, b] + qBinomial u [b, a])).map
      (Nat.castRingHom ℤ) =
      (qBinomial u [a] * qBinomial u [b]).map (Nat.castRingHom ℤ) := by
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, ← qBinomialInt_def]
    rw [← sub_eq_zero]
    calc Polynomial.X * (qBinomialInt u [a, b] + qBinomialInt u [b, a]) -
          qBinomialInt u [a] * qBinomialInt u [b]
        = Polynomial.X * qBinomialInt u [b, a] +
            -1 * qBinomialInt u [a] * qBinomialInt u [b] +
            Polynomial.X * qBinomialInt u [a, b] := by ring
      _ = 0 := hrel
  exact eq_of_map_natCast_eq hint

/-- Sharpness witness for `eq_firstrel1`: when $a = b$, the identity fails on $u = [a]$. -/
theorem not_eq_firstrel1_of_eq (a : α) :
    Polynomial.X * (qBinomial [a] [a, a] + qBinomial [a] [a, a]) ≠
      qBinomial [a] [a] * qBinomial [a] [a] := by
  rw [qBinomial_eq_zero_of_length_lt (by simp), qBinomial_self]
  simp

/-- Three-letter $q$-binomial relation: for $a \neq b$, $b \neq c$, and any word $u$,
$\binom{u}{a}_q \binom{u}{cb}_q + q^2 \binom{u}{abc}_q =
  \binom{u}{c}_q \binom{u}{ab}_q + q^2 \binom{u}{cba}_q$. -/
theorem cor_easy {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (u : List α) :
    qBinomial u [a] * qBinomial u [c, b] + Polynomial.X ^ 2 * qBinomial u [a, b, c] =
      qBinomial u [c] * qBinomial u [a, b] + Polynomial.X ^ 2 * qBinomial u [c, b, a] := by
  have hz : ([a, b, c] : List α).IsChain (· ≠ ·) :=
    List.IsChain.cons_cons hab (List.isChain_pair.mpr hbc)
  have hrel := pro_general_relation2_repaired (List.cons_ne_nil a [b, c]) hz u
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hrel
  rw [Fin.sum_univ_four] at hrel
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    tsub_zero, Nat.reduceSub, tsub_self, zero_tsub, triNat_zero, zero_add, add_zero, pow_zero,
    pow_one, one_mul, List.take_zero, List.take_succ_cons, List.take_nil, List.drop_zero,
    List.drop_succ_cons, List.drop_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, qBinomialInt_nil_right, mul_one, neg_one_sq,
    show triNat 1 = 1 from by rw [triNat_def], show triNat 2 = 3 from by rw [triNat_def],
    show (-1 : Polynomial ℤ) ^ 3 = -1 from by norm_num] at hrel
  have hX : Polynomial.X *
      (qBinomialInt u [a] * qBinomialInt u [c, b] + Polynomial.X ^ 2 * qBinomialInt u [a, b, c]) =
      Polynomial.X *
      (qBinomialInt u [c] * qBinomialInt u [a, b] +
        Polynomial.X ^ 2 * qBinomialInt u [c, b, a]) := by
    rw [← sub_eq_zero]
    calc Polynomial.X * (qBinomialInt u [a] * qBinomialInt u [c, b] +
            Polynomial.X ^ 2 * qBinomialInt u [a, b, c]) -
          Polynomial.X * (qBinomialInt u [c] * qBinomialInt u [a, b] +
            Polynomial.X ^ 2 * qBinomialInt u [c, b, a])
        = -1 * Polynomial.X ^ 3 * qBinomialInt u [c, b, a] +
            Polynomial.X * qBinomialInt u [a] * qBinomialInt u [c, b] +
            -1 * Polynomial.X * qBinomialInt u [a, b] * qBinomialInt u [c] +
            Polynomial.X ^ 3 * qBinomialInt u [a, b, c] := by ring
      _ = 0 := hrel
  have hint := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) hX
  apply eq_of_map_natCast_eq
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    ← qBinomialInt_def] using hint

end Identities

end Papers.arxiv_2402_05657

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2412_02195.FlipTranspose
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sylow $p$-Subgroups of Odd-Dimensional Unitary Groups in Defining Characteristic

This module formalizes Theorem 3.6 of Section 3.2 ($n = 2m + 1$ in defining characteristic
$q = p^f$) of Xingzhong Xu, *On Oliver's $p$-group conjecture for Sylow subgroups of unitary groups*
(`arXiv:2412.02195v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions

* `Papers.arxiv_2412_02195.oddLowerUnitriangularUnitary`: the subgroup $\mathcal{S}_{2m+1}$ of
  lower unitriangular matrices in $\Gamma_{2m+1}(Q_{2m+1}, \mathbb{F}_{q^2})$.
* `Papers.arxiv_2412_02195.oddBlockMat` and `Papers.arxiv_2412_02195.oddBlockElem`: the
  $3 \times 3$ block parametrization $X_{D, P, \alpha}$ of $\mathcal{S}_{2m+1}$.

## Main Results

* `Papers.arxiv_2412_02195.mem_oddLowerUnitriangularUnitary_iff_exists_block`,
  `Papers.arxiv_2412_02195.natCard_oddLowerUnitriangularUnitary`,
  `Papers.arxiv_2412_02195.isPGroup_oddLowerUnitriangularUnitary`, and
  `Papers.arxiv_2412_02195.nonempty_oddLowerUnitriangularUnitary_mulEquiv_sylow`:
  Theorem 3.6 (block form, order $q^{m(2m+1)}$, and Sylow $p$-subgroup isomorphism).
-/

@[expose] public section

namespace Papers.arxiv_2412_02195

open Matrix
open scoped commutatorElement

private theorem mat_inv_one {m : ℕ} {R : Type*} [CommRing R] :
    (1 : Matrix (Fin m) (Fin m) R)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

private theorem zero_row_map_frobeniusConj (m p f : ℕ) [Fact p.Prime] :
    ((0 : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))).map (frobeniusConj p f)) = 0 := by
  ext i j; exact map_zero (frobeniusConj p f)

/-! ### Lower Unitriangular Matrices and $3 \times 3$ Block Algebra (Theorem 3.6) -/

section BlockMatrices

theorem oddLowerUnitriangular_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsLowerUnitriangular A)
    (hB : IsLowerUnitriangular B) : IsLowerUnitriangular (A * B) := by
  rw [isLowerUnitriangular_iff_transpose_isUpperUnitriangular, Matrix.transpose_mul]
  exact ((isLowerUnitriangular_iff_transpose_isUpperUnitriangular B).mp hB).mul
    ((isLowerUnitriangular_iff_transpose_isUpperUnitriangular A).mp hA)

theorem oddLowerUnitriangular_inv {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsLowerUnitriangular A) :
    IsLowerUnitriangular A⁻¹ := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.isUnit_det
  suffices h : ∀ (d : ℕ) (i j : Fin n), i ≤ j → i.1 = d → A⁻¹ i j = if i = j then 1 else 0 from
    ⟨fun i j (hij : i < j) ↦ by simp [h i.1 i j hij.le rfl, ne_of_lt hij],
     fun i ↦ by simp [h i.1 i i le_rfl rfl]⟩
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hij hd
    have hentry := congr_fun (congr_fun hmul i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    have hsum : ∑ k : Fin n, A i k * A⁻¹ k j = A i i * A⁻¹ i j := by
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hne : k ≠ j := fun heq ↦ by subst heq; exact absurd hij (not_le_of_gt hlt)
        simp [ih k.1 (by omega) k j (le_trans (le_of_lt hlt) hij) rfl, hne]
      · rw [hA.1 (show i < k from hgt), zero_mul]
    rwa [hsum, hA.2 i, one_mul] at hentry

theorem oddLowerUnitriangular_pow_p_pow_eq_one {m p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin m) (Fin m) (GaloisField p n)} (hM : IsLowerUnitriangular M) :
    M ^ (p ^ m) = 1 := by
  have hp : p.Prime := Fact.out
  let N : Matrix (Fin m) (Fin m) (GaloisField p n) := M - 1
  have hN_tri : Nᵀ.IsUpperTriangular := fun i j (hij : j < i) ↦ by
    simp only [N, Matrix.transpose_apply, Matrix.sub_apply, hM.1 (show j < i from hij),
      Matrix.one_apply_ne (ne_of_lt hij), sub_self]
  have hN_pow : N ^ m = 0 := by
    apply Matrix.transpose_injective; rw [Matrix.transpose_pow, Matrix.transpose_zero]
    simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hN_tri
      (fun i ↦ by simp [N, hM.2 i])
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
    (le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le m))
  have hN_ppow : N ^ (p ^ m) = 0 := by rw [hr, pow_add, hN_pow, zero_mul]
  have hp0 : (p : Matrix (Fin m) (Fin m) (GaloisField p n)) = 0 := by
    ext i j; simp [Matrix.natCast_apply, CharP.cast_eq_zero]
  rw [show M = 1 + N by simp [N], (Commute.one_left N).add_pow_prime_pow_eq' hp m, one_pow,
    hN_ppow, hp0, zero_mul, add_zero, add_zero]

theorem odd_isConjSkewPersymmetric_zero (m p f : ℕ) [Fact p.Prime] :
    IsConjSkewPersymmetric p f (0 : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) := by
  rw [isConjSkewPersymmetric_def]; ext i j
  simp only [flipTranspose_apply, Matrix.map_apply, Matrix.zero_apply, Matrix.neg_apply, neg_zero]
  exact map_zero (frobeniusConj p f)

theorem odd_isAlphaConjSkewPersymmetric_zero (m p f : ℕ) [Fact p.Prime] :
    IsAlphaConjSkewPersymmetric p f (0 : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) 0 :=
  (isAlphaConjSkewPersymmetric_zero_iff p f 0).mpr (odd_isConjSkewPersymmetric_zero m p f)

section

variable {m p f : ℕ} [Fact p.Prime]

theorem odd_isConjSkewPersymmetric_add
    {P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (h₁ : IsConjSkewPersymmetric p f P₁) (h₂ : IsConjSkewPersymmetric p f P₂) :
    IsConjSkewPersymmetric p f (P₁ + P₂) := by
  rw [isConjSkewPersymmetric_def] at h₁ h₂ ⊢; ext i j
  have e1 := congr_fun (congr_fun h₁ i) j; have e2 := congr_fun (congr_fun h₂ i) j
  simp only [flipTranspose_apply, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply] at e1 e2 ⊢
  rw [map_add (frobeniusConj p f), e1, e2, neg_add]

theorem odd_isConjSkewPersymmetric_neg
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (h : IsConjSkewPersymmetric p f P) :
    IsConjSkewPersymmetric p f (-P) := by
  rw [isConjSkewPersymmetric_def] at h ⊢; ext i j
  have e1 := congr_fun (congr_fun h i) j
  simp only [flipTranspose_apply, Matrix.map_apply, Matrix.neg_apply] at e1 ⊢
  rw [map_neg (frobeniusConj p f), e1]

theorem odd_isConjSkewPersymmetric_sub
    {P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (h₁ : IsConjSkewPersymmetric p f P₁) (h₂ : IsConjSkewPersymmetric p f P₂) :
    IsConjSkewPersymmetric p f (P₁ - P₂) := by
  rw [sub_eq_add_neg]; exact odd_isConjSkewPersymmetric_add h₁ (odd_isConjSkewPersymmetric_neg h₂)

theorem odd_isConjSkewPersymmetric_conj
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hP : IsConjSkewPersymmetric p f P) :
    IsConjSkewPersymmetric p f (D * P * flipTranspose (D.map (frobeniusConj p f))) := by
  rw [isConjSkewPersymmetric_def] at hP ⊢
  rw [Matrix.map_mul, Matrix.map_mul, flipTranspose_mul, flipTranspose_mul]
  have h1 : flipTranspose ((flipTranspose (D.map (frobeniusConj p f))).map
      (frobeniusConj p f)) = D := by
    rw [flipTranspose_map, flipTranspose_involutive]
    ext i j; simp only [Matrix.map_apply, frobeniusConj_frobeniusConj]
  rw [h1, hP]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem odd_flipTranspose_skewDiag_mul_star_mul
    (u v : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    flipTranspose ((skewDiagMatrix m (GaloisField p (f * 2)) *
      (u.map (frobeniusConj p f))ᵀ * v).map (frobeniusConj p f)) =
      skewDiagMatrix m (GaloisField p (f * 2)) * (v.map (frobeniusConj p f))ᵀ * u := by
  ext i j
  simp only [flipTranspose_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one,
    skewDiagMatrix_apply, Matrix.transpose_apply, map_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, frobeniusConj_frobeniusConj,
    Fin.rev_rev, mul_comm]

theorem odd_isUnit_det_flipTranspose_frobeniusConj
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    IsUnit (flipTranspose (D.map (frobeniusConj p f))).det := by
  have hDmap : IsUnit (D.map (frobeniusConj p f)).det :=
    (RingHom.map_det (frobeniusConj p f).toRingHom D).symm ▸ hD.map (frobeniusConj p f).toRingHom
  rw [← skewDiag_mul_transpose_mul_skewDiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((isUnit_det_skewDiagMatrix m _).mul hDmap).mul (isUnit_det_skewDiagMatrix m _)

end

/-- Equivalence splitting `Fin (2 * m + 1)` into `(Fin m ⊕ Fin 1) ⊕ Fin m`. -/
def oddSplitEquiv (m : ℕ) : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun
    | .inl (.inl i) => ⟨i.1, by omega⟩
    | .inl (.inr _) => ⟨m, by omega⟩
    | .inr i => ⟨m + 1 + i.1, by omega⟩
  invFun i :=
    if h1 : i.1 < m then .inl (.inl ⟨i.1, h1⟩)
    else if h2 : i.1 = m then .inl (.inr 0)
    else .inr ⟨i.1 - (m + 1), by omega⟩
  left_inv := by
    rintro ((i | i) | i)
    · simp [i.2]
    · fin_cases i; simp
    · simp [show ¬ m + 1 + i.1 < m by omega, show ¬ m + 1 + i.1 = m by omega]
  right_inv i := by ext; dsimp only; split_ifs with h1 h2 <;> simp <;> omega

private def fromBlocks3 {m : ℕ} {R : Type*}
    (A₁₁ : Matrix (Fin m) (Fin m) R) (A₁₂ : Matrix (Fin m) (Fin 1) R)
    (A₁₃ : Matrix (Fin m) (Fin m) R) (A₂₁ : Matrix (Fin 1) (Fin m) R)
    (A₂₂ : Matrix (Fin 1) (Fin 1) R) (A₂₃ : Matrix (Fin 1) (Fin m) R)
    (A₃₁ : Matrix (Fin m) (Fin m) R) (A₃₂ : Matrix (Fin m) (Fin 1) R)
    (A₃₃ : Matrix (Fin m) (Fin m) R) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) R :=
  Matrix.of fun i j ↦ match i, j with
    | .inl (.inl r), .inl (.inl c) => A₁₁ r c | .inl (.inl r), .inl (.inr c) => A₁₂ r c
    | .inl (.inl r), .inr c => A₁₃ r c | .inl (.inr r), .inl (.inl c) => A₂₁ r c
    | .inl (.inr r), .inl (.inr c) => A₂₂ r c | .inl (.inr r), .inr c => A₂₃ r c
    | .inr r, .inl (.inl c) => A₃₁ r c | .inr r, .inl (.inr c) => A₃₂ r c
    | .inr r, .inr c => A₃₃ r c

private theorem fromBlocks3_apply {m : ℕ} {R : Type*}
    (A₁₁ : Matrix (Fin m) (Fin m) R) (A₁₂ : Matrix (Fin m) (Fin 1) R)
    (A₁₃ : Matrix (Fin m) (Fin m) R) (A₂₁ : Matrix (Fin 1) (Fin m) R)
    (A₂₂ : Matrix (Fin 1) (Fin 1) R) (A₂₃ : Matrix (Fin 1) (Fin m) R)
    (A₃₁ : Matrix (Fin m) (Fin m) R) (A₃₂ : Matrix (Fin m) (Fin 1) R)
    (A₃₃ : Matrix (Fin m) (Fin m) R) (i j : (Fin m ⊕ Fin 1) ⊕ Fin m) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ i j =
      match i, j with
      | .inl (.inl r), .inl (.inl c) => A₁₁ r c | .inl (.inl r), .inl (.inr c) => A₁₂ r c
      | .inl (.inl r), .inr c => A₁₃ r c | .inl (.inr r), .inl (.inl c) => A₂₁ r c
      | .inl (.inr r), .inl (.inr c) => A₂₂ r c | .inl (.inr r), .inr c => A₂₃ r c
      | .inr r, .inl (.inl c) => A₃₁ r c | .inr r, .inl (.inr c) => A₃₂ r c
      | .inr r, .inr c => A₃₃ r c := rfl

private theorem reindex_symm_fromBlocks3 {m : ℕ} {R : Type*}
    (A : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) R) :
    Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm
      (Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m) A) = A := by
  ext i j; simp [Matrix.reindex_apply]

private theorem reindex_odd_mul {m : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) R) :
    Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m) (A * B) =
      Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m) A *
        Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m) B := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((oddSplitEquiv m).symm.sum_comp fun k ↦ A ((oddSplitEquiv m).symm i) k *
    B k ((oddSplitEquiv m).symm j)).symm

private theorem fromBlocks3_inj {m : ℕ} {R : Type*}
    {A₁₁ B₁₁ A₁₃ B₁₃ A₃₁ B₃₁ A₃₃ B₃₃ : Matrix (Fin m) (Fin m) R}
    {A₁₂ B₁₂ A₃₂ B₃₂ : Matrix (Fin m) (Fin 1) R}
    {A₂₁ B₂₁ A₂₃ B₂₃ : Matrix (Fin 1) (Fin m) R} {A₂₂ B₂₂ : Matrix (Fin 1) (Fin 1) R}
    (h : fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
         fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) :
    A₁₁ = B₁₁ ∧ A₁₂ = B₁₂ ∧ A₁₃ = B₁₃ ∧ A₂₁ = B₂₁ ∧ A₂₂ = B₂₂ ∧
    A₂₃ = B₂₃ ∧ A₃₁ = B₃₁ ∧ A₃₂ = B₃₂ ∧ A₃₃ = B₃₃ :=
  ⟨by ext r c; exact congr_fun (congr_fun h (.inl (.inl r))) (.inl (.inl c)),
   by ext r c; exact congr_fun (congr_fun h (.inl (.inl r))) (.inl (.inr c)),
   by ext r c; exact congr_fun (congr_fun h (.inl (.inl r))) (.inr c),
   by ext r c; exact congr_fun (congr_fun h (.inl (.inr r))) (.inl (.inl c)),
   by ext r c; exact congr_fun (congr_fun h (.inl (.inr r))) (.inl (.inr c)),
   by ext r c; exact congr_fun (congr_fun h (.inl (.inr r))) (.inr c),
   by ext r c; exact congr_fun (congr_fun h (.inr r)) (.inl (.inl c)),
   by ext r c; exact congr_fun (congr_fun h (.inr r)) (.inl (.inr c)),
   by ext r c; exact congr_fun (congr_fun h (.inr r)) (.inr c)⟩

private theorem fromBlocks3_one {m : ℕ} {R : Type*} [Zero R] [One R] :
    fromBlocks3 (1 : Matrix (Fin m) (Fin m) R) 0 0 0 (1 : Matrix (Fin 1) (Fin 1) R) 0
      0 0 (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext ((r | r) | r) ((c | c) | c) <;> simp [fromBlocks3_apply, Matrix.one_apply]

private theorem fromBlocks3_multiply {m : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁₁ A₁₃ A₃₁ A₃₃ B₁₁ B₁₃ B₃₁ B₃₃ : Matrix (Fin m) (Fin m) R)
    (A₁₂ A₃₂ B₁₂ B₃₂ : Matrix (Fin m) (Fin 1) R)
    (A₂₁ A₂₃ B₂₁ B₂₃ : Matrix (Fin 1) (Fin m) R) (A₂₂ B₂₂ : Matrix (Fin 1) (Fin 1) R) :
    fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      fromBlocks3
        (A₁₁ * B₁₁ + A₁₂ * B₂₁ + A₁₃ * B₃₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂ + A₁₃ * B₃₂)
        (A₁₁ * B₁₃ + A₁₂ * B₂₃ + A₁₃ * B₃₃) (A₂₁ * B₁₁ + A₂₂ * B₂₁ + A₂₃ * B₃₁)
        (A₂₁ * B₁₂ + A₂₂ * B₂₂ + A₂₃ * B₃₂) (A₂₁ * B₁₃ + A₂₂ * B₂₃ + A₂₃ * B₃₃)
        (A₃₁ * B₁₁ + A₃₂ * B₂₁ + A₃₃ * B₃₁) (A₃₁ * B₁₂ + A₃₂ * B₂₂ + A₃₃ * B₃₂)
        (A₃₁ * B₁₃ + A₃₂ * B₂₃ + A₃₃ * B₃₃) := by
  ext ((r | r) | r) ((c | c) | c) <;>
    simp [fromBlocks3_apply, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

private theorem skewDiagMatrix_odd_eq_reindex (m : ℕ) (R : Type*) [Zero R] [One R] :
    skewDiagMatrix (2 * m + 1) R =
      Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m)
        (fromBlocks3 0 0 (skewDiagMatrix m R)
          0 (1 : Matrix (Fin 1) (Fin 1) R) 0 (skewDiagMatrix m R) 0 0) := by
  apply (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm).injective
  rw [reindex_symm_fromBlocks3]
  ext ((r | r) | r) ((c | c) | c)
  all_goals
    try fin_cases r
    try fin_cases c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, fromBlocks3_apply,
      skewDiagMatrix_apply, oddSplitEquiv, Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | omega

/-- The subgroup $\mathcal{S}_{2m+1}$ of lower unitriangular matrices in
$\Gamma_{2m+1}(Q_{2m+1}, \mathbb{F}_{q^2})$. -/
def oddLowerUnitriangularUnitary (m p f : ℕ) [Fact p.Prime] :
    Subgroup (antiDiagUnitaryGroup (2 * m + 1) p f) where
  carrier := {g | IsLowerUnitriangular g.1.1}
  mul_mem' {a b} ha hb := oddLowerUnitriangular_mul ha hb
  one_mem' := isLowerUnitriangular_one
  inv_mem' {a} ha := by
    have hmul : a.1.1 * (a⁻¹).1.1 = 1 := by
      have h := Units.mul_inv (a.1 : GL (Fin (2 * m + 1)) (GaloisField p (f * 2)))
      rwa [← Subgroup.coe_inv] at h
    have hinv : (a⁻¹).1.1 = a.1.1⁻¹ := (Matrix.inv_eq_right_inv hmul).symm
    change IsLowerUnitriangular (a⁻¹).1.1
    rw [hinv]; exact oddLowerUnitriangular_inv ha

/-- Unfolding equation for `oddLowerUnitriangularUnitary`. -/
theorem oddLowerUnitriangularUnitary_def (m p f : ℕ) [Fact p.Prime] :
    oddLowerUnitriangularUnitary m p f =
      { carrier := {g | IsLowerUnitriangular g.1.1}
        mul_mem' := (oddLowerUnitriangularUnitary m p f).mul_mem'
        one_mem' := (oddLowerUnitriangularUnitary m p f).one_mem'
        inv_mem' := (oddLowerUnitriangularUnitary m p f).inv_mem' } := rfl

/-- Membership characterization for `oddLowerUnitriangularUnitary`. -/
@[simp, grind =]
theorem mem_oddLowerUnitriangularUnitary_iff {m p f : ℕ} [Fact p.Prime]
    {g : antiDiagUnitaryGroup (2 * m + 1) p f} :
    g ∈ oddLowerUnitriangularUnitary m p f ↔ IsLowerUnitriangular g.1.1 := Iff.rfl

/-- The $3 \times 3$ block matrix
$$X_{D, P, \alpha} = \begin{pmatrix} (\overline{D}^F)^{-1} & 0 & 0 \\
\alpha & 1 & 0 \\ D P & -D Q_m \overline{\alpha}^T & D \end{pmatrix}$$
over $\mathbb{F}_{q^2}$ ($q = p^f$), splitting `Fin (2 * m + 1)` into `< m`, `= m`, and `> m`. -/
noncomputable def oddBlockMat (m p f : ℕ) [Fact p.Prime]
    (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (GaloisField p (f * 2)) :=
  Matrix.of fun i j ↦
    if hi1 : i.1 < m then
      if hj1 : j.1 < m then
        (flipTranspose (D.map (frobeniusConj p f)))⁻¹ ⟨i.1, hi1⟩ ⟨j.1, hj1⟩
      else 0
    else if hi2 : i.1 = m then
      if hj1 : j.1 < m then α 0 ⟨j.1, hj1⟩
      else if hj2 : j.1 = m then 1
      else 0
    else
      if hj1 : j.1 < m then (D * P) ⟨i.1 - (m + 1), by omega⟩ ⟨j.1, hj1⟩
      else if hj2 : j.1 = m then
        (-(D * skewDiagMatrix m (GaloisField p (f * 2)) *
          (α.map (frobeniusConj p f))ᵀ)) ⟨i.1 - (m + 1), by omega⟩ 0
      else D ⟨i.1 - (m + 1), by omega⟩ ⟨j.1 - (m + 1), by omega⟩

section

variable {m p f : ℕ} [Fact p.Prime]

private theorem oddBlockMat_eq_reindex_fromBlocks3
    (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    oddBlockMat m p f D P α =
      Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m)
        (fromBlocks3
          (flipTranspose (D.map (frobeniusConj p f)))⁻¹ 0 0 α 1 0 (D * P)
          (-(D * skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ)) D) := by
  apply (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm).injective
  rw [reindex_symm_fromBlocks3]
  ext ((r | r) | r) ((c | c) | c)
  all_goals
    try fin_cases r
    try fin_cases c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, oddBlockMat,
      fromBlocks3_apply, oddSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
    split_ifs <;> first
      | rfl
      | omega
      | (apply congr_arg₂ _ <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega)

/-- `oddBlockMat` is lower unitriangular whenever `D` is lower unitriangular. -/
theorem oddBlockMat_isLowerUnitriangular
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))} (hD : IsLowerUnitriangular D) :
    IsLowerUnitriangular (oddBlockMat m p f D P α) := by
  have hDmap : IsLowerUnitriangular (D.map (frobeniusConj p f)) :=
    ⟨fun i j hij ↦ by rw [Matrix.map_apply, hD.1 hij]; exact map_zero (frobeniusConj p f),
     fun i ↦ by simp only [Matrix.map_apply, hD.2 i, map_one]⟩
  have hB : IsLowerUnitriangular (flipTranspose (D.map (frobeniusConj p f)))⁻¹ :=
    oddLowerUnitriangular_inv hDmap.flipTranspose
  refine ⟨fun i j (hij : i < j) ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i.1 < j.1 := hij
    simp only [oddBlockMat, Matrix.of_apply]
    split_ifs with hi1 hj1 hi2 hj1' hj2 hj1'' hj2'
    · exact hB.1 (show (⟨i.1, hi1⟩ : Fin m) < ⟨j.1, hj1⟩ from hij')
    · rfl
    · omega
    · omega
    · rfl
    · omega
    · omega
    · exact hD.1 (show (⟨i.1 - (m + 1), by omega⟩ : Fin m) < ⟨j.1 - (m + 1), by omega⟩ by
        simp [Fin.lt_def]; omega)
  · simp only [oddBlockMat, Matrix.of_apply]
    split_ifs with hi1 hi2
    · exact hB.2 ⟨i.1, hi1⟩
    · rfl
    · exact hD.2 ⟨i.1 - (m + 1), by omega⟩

private theorem flipTranspose_map_frobeniusConj_inv
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    (flipTranspose (D.map (frobeniusConj p f)))⁻¹ =
      flipTranspose (D⁻¹.map (frobeniusConj p f)) := by
  have hmap : IsUnit (D.map (frobeniusConj p f)).det :=
    (RingHom.map_det (frobeniusConj p f).toRingHom D).symm ▸ hD.map (frobeniusConj p f).toRingHom
  rw [flipTranspose_inv hmap]; congr 1
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv D hD, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem star_inv_flipTranspose_frobeniusConj
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    (((flipTranspose (D.map (frobeniusConj p f)))⁻¹).map (frobeniusConj p f))ᵀ *
      skewDiagMatrix m (GaloisField p (f * 2)) =
      skewDiagMatrix m (GaloisField p (f * 2)) * D⁻¹ := by
  rw [flipTranspose_map_frobeniusConj_inv hD]
  have h1 : (flipTranspose (D⁻¹.map (frobeniusConj p f))).map (frobeniusConj p f) =
      flipTranspose D⁻¹ := by
    rw [flipTranspose_map]; ext i j; simp only [Matrix.map_apply, frobeniusConj_frobeniusConj]
  rw [h1, ← flipTranspose_transpose, ← skewDiag_mul_transpose_mul_skewDiag,
    Matrix.transpose_transpose, Matrix.mul_assoc, skewDiagMatrix_mul_self, Matrix.mul_one]

private theorem star_mul_skewDiag_mul_inv_flipTranspose
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    (D.map (frobeniusConj p f))ᵀ * skewDiagMatrix m (GaloisField p (f * 2)) *
      (flipTranspose (D.map (frobeniusConj p f)))⁻¹ =
      skewDiagMatrix m (GaloisField p (f * 2)) := by
  let Q := skewDiagMatrix m (GaloisField p (f * 2)); let σ := frobeniusConj p f
  have h1 : (D.map σ)ᵀ = Q * flipTranspose (D.map σ) * Q := by
    rw [← skewDiag_mul_transpose_mul_skewDiag]; dsimp only [Q]
    simp only [Matrix.mul_assoc, skewDiagMatrix_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, skewDiagMatrix_mul_self, Matrix.one_mul]
  calc (D.map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹
      = Q * (flipTranspose (D.map σ) * (Q * Q)) * (flipTranspose (D.map σ))⁻¹ := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = Q * (flipTranspose (D.map σ) * (flipTranspose (D.map σ))⁻¹) := by
          rw [skewDiagMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = Q := by
          rw [Matrix.mul_nonsing_inv _ (odd_isUnit_det_flipTranspose_frobeniusConj hD),
            Matrix.mul_one]

/-- Block multiplication law for `oddBlockMat`. -/
theorem oddBlockMat_mul
    {D D' P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsUnit D.det) (hD' : IsUnit D'.det) :
    oddBlockMat m p f D P α * oddBlockMat m p f D' P' α' =
      oddBlockMat m p f (D * D')
        (D'⁻¹ * P * (flipTranspose (D'.map (frobeniusConj p f)))⁻¹ -
          D'⁻¹ * skewDiagMatrix m (GaloisField p (f * 2)) *
            (α.map (frobeniusConj p f))ᵀ * α' + P')
        (α * (flipTranspose (D'.map (frobeniusConj p f)))⁻¹ + α') := by
  let σ := frobeniusConj p f; let Q := skewDiagMatrix m (GaloisField p (f * 2))
  apply (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm).injective
  rw [oddBlockMat_eq_reindex_fromBlocks3, oddBlockMat_eq_reindex_fromBlocks3,
    oddBlockMat_eq_reindex_fromBlocks3, ← reindex_odd_mul,
    reindex_symm_fromBlocks3, reindex_symm_fromBlocks3, fromBlocks3_multiply]
  have h11 : (flipTranspose (D.map σ))⁻¹ * (flipTranspose (D'.map σ))⁻¹ =
      (flipTranspose ((D * D').map σ))⁻¹ := by
    rw [Matrix.map_mul, flipTranspose_mul]; refine (Matrix.inv_eq_right_inv ?_).symm
    calc (flipTranspose (D'.map σ) * flipTranspose (D.map σ)) *
          ((flipTranspose (D.map σ))⁻¹ * (flipTranspose (D'.map σ))⁻¹)
        = flipTranspose (D'.map σ) * ((flipTranspose (D.map σ) *
            (flipTranspose (D.map σ))⁻¹) * (flipTranspose (D'.map σ))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ (odd_isUnit_det_flipTranspose_frobeniusConj hD),
              Matrix.one_mul,
              Matrix.mul_nonsing_inv _ (odd_isUnit_det_flipTranspose_frobeniusConj hD')]
  have h31 : D * P * (flipTranspose (D'.map σ))⁻¹ +
      -(D * Q * (α.map σ)ᵀ) * α' + D * (D' * P') =
      D * D' * (D'⁻¹ * P * (flipTranspose (D'.map σ))⁻¹ -
        D'⁻¹ * Q * (α.map σ)ᵀ * α' + P') := by
    calc D * P * (flipTranspose (D'.map σ))⁻¹ + -(D * Q * (α.map σ)ᵀ) * α' + D * (D' * P')
        = D * ((D' * D'⁻¹) * P * (flipTranspose (D'.map σ))⁻¹ -
            (D' * D'⁻¹) * Q * (α.map σ)ᵀ * α' + D' * P') := by
            rw [Matrix.mul_nonsing_inv D' hD', Matrix.one_mul, Matrix.one_mul]
            simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
              sub_eq_add_neg, add_assoc]
      _ = D * D' * (D'⁻¹ * P * (flipTranspose (D'.map σ))⁻¹ -
            D'⁻¹ * Q * (α.map σ)ᵀ * α' + P') := by
            simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
  have h32 : -(D * Q * (α.map σ)ᵀ) * (1 : Matrix (Fin 1) (Fin 1) _) +
      D * -(D' * Q * (α'.map σ)ᵀ) =
      -(D * D' * Q * (((α * (flipTranspose (D'.map σ))⁻¹ + α').map σ)ᵀ)) := by
    rw [Matrix.map_add _ (map_add _), Matrix.transpose_add, Matrix.map_mul, Matrix.transpose_mul]
    have hQconj : Q * (((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ = D'⁻¹ * Q := by
      dsimp only [Q]
      calc skewDiagMatrix m _ * (((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ
          = skewDiagMatrix m _ * ((((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ *
              (skewDiagMatrix m _ * skewDiagMatrix m _)) := by
              rw [skewDiagMatrix_mul_self, Matrix.mul_one]
        _ = skewDiagMatrix m _ * (((((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ *
              skewDiagMatrix m _) * skewDiagMatrix m _) := by
              simp only [Matrix.mul_assoc]
        _ = (skewDiagMatrix m _ * skewDiagMatrix m _) * (D'⁻¹ * skewDiagMatrix m _) := by
              rw [star_inv_flipTranspose_frobeniusConj hD']; simp only [Matrix.mul_assoc]
        _ = D'⁻¹ * skewDiagMatrix m _ := by rw [skewDiagMatrix_mul_self, Matrix.one_mul]
    calc -(D * Q * (α.map σ)ᵀ) * (1 : Matrix (Fin 1) (Fin 1) _) + D * -(D' * Q * (α'.map σ)ᵀ)
        = -(D * (D' * D'⁻¹) * Q * (α.map σ)ᵀ) + -(D * D' * Q * (α'.map σ)ᵀ) := by
            rw [Matrix.mul_nonsing_inv D' hD', Matrix.mul_one, Matrix.mul_one, Matrix.mul_neg]
            simp only [Matrix.mul_assoc]
      _ = -(D * D' * (Q * (((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ) * (α.map σ)ᵀ) +
            -(D * D' * Q * (α'.map σ)ᵀ) := by simp only [Matrix.mul_assoc, hQconj]
      _ = -(D * D' * Q * ((((flipTranspose (D'.map σ))⁻¹).map σ)ᵀ * (α.map σ)ᵀ +
            (α'.map σ)ᵀ)) := by
            simp only [Matrix.mul_add, ← Matrix.mul_assoc, neg_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add]
  dsimp only [Q, σ] at h32
  congr 1
  simpa only [Matrix.mul_one] using h32

end

/-- The identity block matrix $X_{1, 0, 0}$ is the identity matrix. -/
@[simp]
theorem oddBlockMat_one (m p f : ℕ) [Fact p.Prime] :
    oddBlockMat m p f 1 0 0 = 1 := by
  apply (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm).injective
  rw [oddBlockMat_eq_reindex_fromBlocks3, reindex_symm_fromBlocks3,
    Matrix.map_one _ (map_zero _) (map_one _), flipTranspose_one, mat_inv_one,
    Matrix.mul_zero, zero_row_map_frobeniusConj, Matrix.transpose_zero,
    Matrix.mul_zero, neg_zero, fromBlocks3_one]
  ext ((r | r) | r) ((c | c) | c) <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

section

variable {m p f : ℕ} [Fact p.Prime]

/-- Injectivity of `oddBlockMat` whenever `D₁` is invertible. -/
theorem oddBlockMat_injective
    {D₁ D₂ P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α₁ α₂ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))} (hD₁ : IsUnit D₁.det)
    (h : oddBlockMat m p f D₁ P₁ α₁ = oddBlockMat m p f D₂ P₂ α₂) :
    D₁ = D₂ ∧ P₁ = P₂ ∧ α₁ = α₂ := by
  have h' := congrArg (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm) h
  rw [oddBlockMat_eq_reindex_fromBlocks3, oddBlockMat_eq_reindex_fromBlocks3,
    reindex_symm_fromBlocks3, reindex_symm_fromBlocks3] at h'
  obtain ⟨_, _, _, hα, _, _, hDP, _, hD⟩ := fromBlocks3_inj h'
  refine ⟨hD, ?_, hα⟩; subst hD
  calc P₁ = (D₁⁻¹ * D₁) * P₁ := by rw [Matrix.nonsing_inv_mul D₁ hD₁, Matrix.one_mul]
    _ = D₁⁻¹ * (D₁ * P₂) := by rw [Matrix.mul_assoc, hDP]
    _ = P₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul D₁ hD₁, Matrix.one_mul]

theorem oddBlockMat_conj_skewDiag
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsUnit D.det) (hP : IsAlphaConjSkewPersymmetric p f α P) :
    ((oddBlockMat m p f D P α).map (frobeniusConj p f))ᵀ *
      skewDiagMatrix (2 * m + 1) (GaloisField p (f * 2)) *
      oddBlockMat m p f D P α =
      skewDiagMatrix (2 * m + 1) (GaloisField p (f * 2)) := by
  let σ := frobeniusConj p f; let Q := skewDiagMatrix m (GaloisField p (f * 2))
  apply (Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm).injective
  rw [oddBlockMat_eq_reindex_fromBlocks3, skewDiagMatrix_odd_eq_reindex]
  have hrew : ((Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m)
      (fromBlocks3 (flipTranspose (D.map σ))⁻¹ 0 0 α 1 0
        (D * P) (-(D * Q * (α.map σ)ᵀ)) D)).map σ)ᵀ =
      Matrix.reindex (oddSplitEquiv m) (oddSplitEquiv m)
        (((fromBlocks3 (flipTranspose (D.map σ))⁻¹ 0 0 α 1 0
          (D * P) (-(D * Q * (α.map σ)ᵀ)) D).map σ)ᵀ) := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hrew, ← reindex_odd_mul, ← reindex_odd_mul,
    reindex_symm_fromBlocks3, reindex_symm_fromBlocks3]
  have hmap3 : ((fromBlocks3 (flipTranspose (D.map σ))⁻¹ 0 0 α 1 0
      (D * P) (-(D * Q * (α.map σ)ᵀ)) D).map σ)ᵀ =
      fromBlocks3 (((flipTranspose (D.map σ))⁻¹).map σ)ᵀ (α.map σ)ᵀ ((D * P).map σ)ᵀ
        0 1 ((-(D * Q * (α.map σ)ᵀ)).map σ)ᵀ 0 0 (D.map σ)ᵀ := by
    ext ((r | r) | r) ((c | c) | c)
    all_goals
      try fin_cases r
      try fin_cases c
      simp [fromBlocks3_apply, Matrix.map_apply, Matrix.transpose_apply,
        Matrix.mul_apply, map_sum, map_mul, mul_comm]
  rw [hmap3, fromBlocks3_multiply, fromBlocks3_multiply]
  have hconj := star_inv_flipTranspose_frobeniusConj hD
  have h31 := star_mul_skewDiag_mul_inv_flipTranspose hD
  have h13 : (((flipTranspose (D.map σ))⁻¹).map σ)ᵀ * Q * D = Q := by
    rw [hconj, Matrix.mul_assoc, Matrix.nonsing_inv_mul D hD, Matrix.mul_one]
  have h12 : (α.map σ)ᵀ +
      (((flipTranspose (D.map σ))⁻¹).map σ)ᵀ * Q * -(D * Q * (α.map σ)ᵀ) = 0 := by
    rw [hconj]
    calc (α.map σ)ᵀ + Q * D⁻¹ * -(D * Q * (α.map σ)ᵀ)
        = (α.map σ)ᵀ + -(Q * (D⁻¹ * D) * Q * (α.map σ)ᵀ) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.nonsing_inv_mul D hD, Matrix.mul_one, skewDiagMatrix_mul_self,
              Matrix.one_mul, add_neg_cancel]
  have h21 : α +
      ((-(D * Q * (α.map σ)ᵀ)).map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹ = 0 := by
    have hα : ((α.map σ)ᵀ.map σ)ᵀ = α := by
      ext i j; simp only [σ, Matrix.map_apply, Matrix.transpose_apply, frobeniusConj_frobeniusConj]
    have hQσ : (Q.map σ)ᵀ = Q := by
      ext i j; simp only [Q, Matrix.transpose_apply, Matrix.map_apply, skewDiagMatrix_apply]
      split_ifs with h1 h2 h2
      · exact map_one σ
      · exact absurd (Fin.rev_eq_iff.mp h1.symm) h2
      · exact absurd (Fin.rev_eq_iff.mp h2.symm) h1
      · exact map_zero σ
    have hneg_map : ((-(D * Q * (α.map σ)ᵀ)).map σ)ᵀ = -(α * Q * (D.map σ)ᵀ) := by
      rw [Matrix.map_neg (M := D * Q * (α.map σ)ᵀ) ⇑σ (map_neg σ), Matrix.transpose_neg,
        Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul, hα, hQσ,
        Matrix.mul_assoc]
    rw [hneg_map]
    calc α + -(α * Q * (D.map σ)ᵀ) * Q * (flipTranspose (D.map σ))⁻¹
        = α + -(α * (Q * ((D.map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹))) := by
            simp only [Matrix.neg_mul, ← Matrix.mul_assoc]
      _ = α + -(α * (Q * Q)) := by rw [h31]
      _ = 0 := by rw [skewDiagMatrix_mul_self, Matrix.mul_one, add_neg_cancel]
  have h11 : ((D * P).map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹ +
      (α.map σ)ᵀ * α +
      (((flipTranspose (D.map σ))⁻¹).map σ)ᵀ * Q * (D * P) = 0 := by
    rw [hconj, Matrix.map_mul, Matrix.transpose_mul]
    have hterm1 : Q * D⁻¹ * (D * P) = Q * P := by
      calc Q * D⁻¹ * (D * P) = Q * (D⁻¹ * D) * P := by simp only [Matrix.mul_assoc]
        _ = Q * P := by rw [Matrix.nonsing_inv_mul D hD, Matrix.mul_one]
    have hterm3 : (P.map σ)ᵀ * (D.map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹ =
        Q * flipTranspose (P.map σ) := by
      calc (P.map σ)ᵀ * (D.map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹
          = (P.map σ)ᵀ * ((D.map σ)ᵀ * Q * (flipTranspose (D.map σ))⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (Q * Q) * (P.map σ)ᵀ * Q := by rw [h31, skewDiagMatrix_mul_self, Matrix.one_mul]
        _ = Q * flipTranspose (P.map σ) := by
              dsimp only [Q]
              rw [← skewDiag_mul_transpose_mul_skewDiag]; simp only [Matrix.mul_assoc]
    rw [hterm3, hterm1]
    calc Q * flipTranspose (P.map σ) + (α.map σ)ᵀ * α + Q * P
        = Q * (P + flipTranspose (P.map σ)) + (α.map σ)ᵀ * α := by
            rw [Matrix.mul_add]; abel
      _ = 0 := by
            rw [(isAlphaConjSkewPersymmetric_def p f α P).mp hP]
            simp only [Matrix.mul_neg, ← Matrix.mul_assoc]
            rw [skewDiagMatrix_mul_self, Matrix.one_mul, neg_add_cancel]
  dsimp only [Q, σ] at *
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, h11, h12, h13, h31]
  congr 1
  rw [add_comm]
  exact h21

end

/-- Group element $X_{D, P, \alpha} \in \mathcal{S}_{2m+1}$. -/
noncomputable def oddBlockElem (m p f : ℕ) [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsAlphaConjSkewPersymmetric p f α P) :
    oddLowerUnitriangularUnitary m p f :=
  ⟨⟨Matrix.GeneralLinearGroup.mk'' (oddBlockMat m p f D P α)
      (oddBlockMat_isLowerUnitriangular hD).isUnit_det,
    (mem_antiDiagUnitaryGroup_iff _).mpr
      (oddBlockMat_conj_skewDiag hD.isUnit_det hP)⟩,
   (mem_oddLowerUnitriangularUnitary_iff).mpr (oddBlockMat_isLowerUnitriangular hD)⟩

@[simp]
theorem oddBlockElem_val_val {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsAlphaConjSkewPersymmetric p f α P) :
    (oddBlockElem m p f hD hP).1.1.1 = oddBlockMat m p f D P α :=
  rfl

/-- Extensionality for elements of `oddLowerUnitriangularUnitary m p f` via underlying matrices. -/
theorem oddBlockElem_ext {m p f : ℕ} [Fact p.Prime]
    {g₁ g₂ : oddLowerUnitriangularUnitary m p f} (h : g₁.1.1.1 = g₂.1.1.1) : g₁ = g₂ :=
  Subtype.ext (Subtype.ext (Units.ext h))

/-- Element $X_{1, P, 0} \in \mathcal{A}_0$ for $0$-conjugate-skew-persymmetric $P$. -/
noncomputable def oddA0Elem {m p f : ℕ} [Fact p.Prime]
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) : oddLowerUnitriangularUnitary m p f :=
  oddBlockElem m p f (isLowerUnitriangular_one (m := Fin m))
    ((isAlphaConjSkewPersymmetric_zero_iff p f P).mpr hP)

@[simp]
theorem oddA0Elem_val_val {m p f : ℕ} [Fact p.Prime]
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) :
    (oddA0Elem hP).1.1.1 = oddBlockMat m p f 1 P 0 :=
  rfl

/-- Unfolding equation for `oddA0Elem`. -/
theorem oddA0Elem_def {m p f : ℕ} [Fact p.Prime]
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) :
    oddA0Elem hP = oddBlockElem m p f (isLowerUnitriangular_one (m := Fin m))
      ((isAlphaConjSkewPersymmetric_zero_iff p f P).mpr hP) :=
  rfl

/-- Element $X_{D, 0, 0} \in \mathcal{D}$ for lower unitriangular $D$. -/
noncomputable def oddDElem {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) : oddLowerUnitriangularUnitary m p f :=
  oddBlockElem m p f hD (odd_isAlphaConjSkewPersymmetric_zero m p f)

@[simp]
theorem oddDElem_val_val {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) :
    (oddDElem hD).1.1.1 = oddBlockMat m p f D 0 0 :=
  rfl

variable {m p f : ℕ} [Fact p.Prime]

/-- Right multiplication of $X_{D, P, \alpha}$ by $X_{1, P', \alpha'}$. -/
theorem oddBlockMat_mul_one_right
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det)
    (P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    oddBlockMat m p f D P α * oddBlockMat m p f 1 P' α' =
      oddBlockMat m p f D
        (P - skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α' + P')
        (α + α') := by
  simpa only [Matrix.mul_one, Matrix.one_mul, mat_inv_one,
    Matrix.map_one _ (map_zero _) (map_one _), flipTranspose_one] using
    oddBlockMat_mul (m := m) (p := p) (f := f) (D := D) (D' := 1) (P := P) (P' := P')
      (α := α) (α' := α') hD isLowerUnitriangular_one.isUnit_det

/-- Left multiplication of $X_{D', P', \alpha'}$ by $X_{1, P, 0}$. -/
theorem oddBlockMat_mul_one_left
    {D' P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))} (hD' : IsUnit D'.det) :
    oddBlockMat m p f 1 P 0 * oddBlockMat m p f D' P' α' =
      oddBlockMat m p f D'
        (D'⁻¹ * P * (flipTranspose (D'.map (frobeniusConj p f)))⁻¹ + P') α' := by
  simpa only [Matrix.one_mul, zero_row_map_frobeniusConj, Matrix.transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add] using
    oddBlockMat_mul (m := m) (p := p) (f := f) (D := 1) (D' := D') (P := P) (P' := P')
      (α := 0) (α' := α') isLowerUnitriangular_one.isUnit_det hD'

theorem oddBlockElem_inj
    {D₁ D₂ P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α₁ α₂ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    {hD₁ : IsLowerUnitriangular D₁} {hP₁ : IsAlphaConjSkewPersymmetric p f α₁ P₁}
    {hD₂ : IsLowerUnitriangular D₂} {hP₂ : IsAlphaConjSkewPersymmetric p f α₂ P₂}
    (h : oddBlockElem m p f hD₁ hP₁ = oddBlockElem m p f hD₂ hP₂) :
    D₁ = D₂ ∧ P₁ = P₂ ∧ α₁ = α₂ :=
  oddBlockMat_injective hD₁.isUnit_det
    (congrArg (fun g : oddLowerUnitriangularUnitary m p f ↦ g.1.1.1) h)

@[simp]
theorem oddBlockElem_one :
    oddBlockElem m p f (isLowerUnitriangular_one (m := Fin m))
      (odd_isAlphaConjSkewPersymmetric_zero m p f) = 1 :=
  oddBlockElem_ext (oddBlockMat_one m p f)

/-- Lower-right block $D_3 = D_1 D_2$ in a product
$X_{D_1, P_1, \alpha_1} X_{D_2, P_2, \alpha_2} = X_{D_3, P_3, \alpha_3}$. -/
theorem oddBlockElem_mul_D_eq
    {D₁ D₂ D₃ P₁ P₂ P₃ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α₁ α₂ α₃ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    {hD₁ : IsLowerUnitriangular D₁} {hP₁ : IsAlphaConjSkewPersymmetric p f α₁ P₁}
    {hD₂ : IsLowerUnitriangular D₂} {hP₂ : IsAlphaConjSkewPersymmetric p f α₂ P₂}
    {hD₃ : IsLowerUnitriangular D₃} {hP₃ : IsAlphaConjSkewPersymmetric p f α₃ P₃}
    (h : oddBlockElem m p f hD₁ hP₁ * oddBlockElem m p f hD₂ hP₂ =
      oddBlockElem m p f hD₃ hP₃) :
    D₃ = D₁ * D₂ := by
  have hmat := congrArg (fun g : oddLowerUnitriangularUnitary m p f ↦ g.1.1.1) h
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, oddBlockElem_val_val,
    oddBlockElem_val_val, oddBlockElem_val_val,
    oddBlockMat_mul hD₁.isUnit_det hD₂.isUnit_det] at hmat
  exact (oddBlockMat_injective (oddLowerUnitriangular_mul hD₁ hD₂).isUnit_det hmat).1.symm

/-- Lower-right block $D_1 = D^{-1}$ in an inverse
$X_{D, P, \alpha}^{-1} = X_{D_1, P_1, \alpha_1}$. -/
theorem oddBlockElem_inv_D_eq
    {D D₁ P P₁ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α₁ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    {hD : IsLowerUnitriangular D} {hP : IsAlphaConjSkewPersymmetric p f α P}
    {hD₁ : IsLowerUnitriangular D₁} {hP₁ : IsAlphaConjSkewPersymmetric p f α₁ P₁}
    (h : ((oddBlockElem m p f hD hP).1)⁻¹ =
      (oddBlockElem m p f hD₁ hP₁ : antiDiagUnitaryGroup (2 * m + 1) p f)) :
    D₁ = D⁻¹ := by
  have hmul : oddBlockElem m p f hD₁ hP₁ * oddBlockElem m p f hD hP = 1 :=
    Subtype.ext (by rw [Subgroup.coe_mul, ← h, inv_mul_cancel, OneMemClass.coe_one])
  rw [← oddBlockElem_one] at hmul
  have h1 : D₁ * D = 1 := (oddBlockElem_mul_D_eq hmul).symm
  calc D₁ = D₁ * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv D hD.isUnit_det, Matrix.mul_one]
    _ = (D₁ * D) * D⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = D⁻¹ := by rw [h1, Matrix.one_mul]

/-- **Theorem 3.6 (Block characterization of $\mathcal{S}_{2m+1}$)**:
an element $g \in \Gamma_{2m+1}(Q_{2m+1}, \mathbb{F}_{q^2})$ lies in
`oddLowerUnitriangularUnitary m p f` iff $g = X_{D, P, \alpha}$ for lower unitriangular $D$,
$1 \times m$ vector $\alpha$, and $\alpha$-conjugate-skew-persymmetric $P$. -/
theorem mem_oddLowerUnitriangularUnitary_iff_exists_block
    (g : antiDiagUnitaryGroup (2 * m + 1) p f) :
    g ∈ oddLowerUnitriangularUnitary m p f ↔
      ∃ (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
        (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
        (hD : IsLowerUnitriangular D) (hP : IsAlphaConjSkewPersymmetric p f α P),
        g = (oddBlockElem m p f hD hP : antiDiagUnitaryGroup (2 * m + 1) p f) := by
  constructor
  · intro hg
    rw [mem_oddLowerUnitriangularUnitary_iff] at hg
    let K := GaloisField p (f * 2); let σ := frobeniusConj p f; let Q := skewDiagMatrix m K
    let reidx (X : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K) :=
      Matrix.reindex (oddSplitEquiv m).symm (oddSplitEquiv m).symm X
    let M := reidx g.1.1
    let B := Matrix.of fun r c ↦ M (.inl (.inl r)) (.inl (.inl c))
    let α := Matrix.of fun r c ↦ M (.inl (.inr r)) (.inl (.inl c))
    let C := Matrix.of fun r c ↦ M (.inr r) (.inl (.inl c))
    let β := Matrix.of fun r c ↦ M (.inr r) (.inl (.inr c))
    let D := Matrix.of fun r c ↦ M (.inr r) (.inr c)
    have hM_eq : M = fromBlocks3 B 0 0 α 1 0 C β D := by
      ext ((r | r) | r) ((c | c) | c) <;> (try fin_cases r) <;> (try fin_cases c) <;> (try rfl)
      · simpa [M, reidx, fromBlocks3_apply, oddSplitEquiv] using
          hg.1 (show (⟨r.1, by omega⟩ : Fin _) < ⟨m, by omega⟩ from r.2)
      · simpa [M, reidx, fromBlocks3_apply, oddSplitEquiv] using
          hg.1 (show (⟨r.1, by omega⟩ : Fin _) < ⟨m + 1 + c.1, by omega⟩ by
            simp [Fin.lt_def]; omega)
      · simpa [M, reidx, fromBlocks3_apply, oddSplitEquiv] using hg.2 ⟨m, by omega⟩
      · simpa [M, reidx, fromBlocks3_apply, oddSplitEquiv] using
          hg.1 (show (⟨m, by omega⟩ : Fin _) < ⟨m + 1 + c.1, by omega⟩ by
            simp [Fin.lt_def]; omega)
    have hD : IsLowerUnitriangular D :=
      ⟨fun r c (hrc : r < c) ↦ by
        have hlt : (⟨m + 1 + r.1, by omega⟩ : Fin (2 * m + 1)) < ⟨m + 1 + c.1, by omega⟩ := by
          simp only [Fin.lt_def] at hrc ⊢; omega
        simpa [D, M, reidx, oddSplitEquiv] using hg.1 hlt,
       fun r ↦ by simpa [D, M, reidx, oddSplitEquiv] using hg.2 ⟨m + 1 + r.1, by omega⟩⟩
    have hunit' := congrArg reidx ((mem_antiDiagUnitaryGroup_iff g.1).mp g.2)
    have hM_star : reidx ((g.1.1.map σ)ᵀ) = (M.map σ)ᵀ := by
      ext i j; simp [reidx, M, Matrix.reindex_apply]
    have hQ_odd : reidx (skewDiagMatrix (2 * m + 1) K) = fromBlocks3 0 0 Q 0 1 0 Q 0 0 := by
      dsimp only [reidx]; rw [skewDiagMatrix_odd_eq_reindex, reindex_symm_fromBlocks3]
    have hreidx_mul : ∀ X Y : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K,
        reidx (X * Y) = reidx X * reidx Y := fun X Y ↦ by
      ext i j; simp only [reidx, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact ((oddSplitEquiv m).sum_comp fun k ↦
        X ((oddSplitEquiv m) i) k * Y k ((oddSplitEquiv m) j)).symm
    rw [hreidx_mul, hreidx_mul, hM_star, hQ_odd] at hunit'
    change (M.map σ)ᵀ * fromBlocks3 0 0 Q 0 1 0 Q 0 0 * M = fromBlocks3 0 0 Q 0 1 0 Q 0 0 at hunit'
    have hM_tr : ((fromBlocks3 B 0 0 α 1 0 C β D).map σ)ᵀ =
        fromBlocks3 (B.map σ)ᵀ (α.map σ)ᵀ (C.map σ)ᵀ 0 1 (β.map σ)ᵀ 0 0 (D.map σ)ᵀ := by
      ext ((r | r) | r) ((c | c) | c)
      all_goals
        try fin_cases r
        try fin_cases c
        simp [fromBlocks3_apply, Matrix.map_apply, Matrix.transpose_apply]
    rw [hM_eq, hM_tr, fromBlocks3_multiply, fromBlocks3_multiply] at hunit'
    simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add] at hunit'
    obtain ⟨heq11, heq12, heq13, _, _, _, _, _, _⟩ := fromBlocks3_inj hunit'
    have hFD_B : flipTranspose (B.map σ) * D = 1 := by
      rw [← skewDiag_mul_transpose_mul_skewDiag]
      calc skewDiagMatrix m K * (B.map σ)ᵀ * skewDiagMatrix m K * D
          = Q * ((B.map σ)ᵀ * Q * D) := by simp only [Q, Matrix.mul_assoc]
        _ = Q * Q := by rw [heq13]
        _ = 1 := skewDiagMatrix_mul_self m K
    have hFD_inv : (flipTranspose (D.map σ))⁻¹ = B := by
      refine Matrix.inv_eq_right_inv ?_
      have h1 := congrArg (fun X ↦ (flipTranspose X).map σ) hFD_B
      rw [flipTranspose_mul, flipTranspose_involutive, flipTranspose_one,
        Matrix.map_mul, ← flipTranspose_map, Matrix.map_one _ (map_zero _) (map_one _)] at h1
      have hB : (B.map σ).map σ = B := by
        ext i j; simp only [σ, Matrix.map_apply, frobeniusConj_frobeniusConj]
      rwa [hB] at h1
    have hB_star_Q : (B.map σ)ᵀ * Q = Q * D⁻¹ := by
      rw [← hFD_inv]; exact star_inv_flipTranspose_frobeniusConj hD.isUnit_det
    have hβ : β = -(D * Q * (α.map σ)ᵀ) := by
      rw [hB_star_Q] at heq12
      have h1 : Q * D⁻¹ * β = -(α.map σ)ᵀ := eq_neg_of_add_eq_zero_right heq12
      calc β = (D * (Q * Q) * D⁻¹) * β := by
              rw [skewDiagMatrix_mul_self, Matrix.mul_one, Matrix.mul_nonsing_inv D hD.isUnit_det,
                Matrix.one_mul]
        _ = D * Q * (Q * D⁻¹ * β) := by simp only [Matrix.mul_assoc]
        _ = -(D * Q * (α.map σ)ᵀ) := by rw [h1, Matrix.mul_neg]
    let P : Matrix (Fin m) (Fin m) K := D⁻¹ * C
    have hC : C = D * P := by
      simp only [P, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD.isUnit_det, Matrix.one_mul]
    have hB_right : (D.map σ)ᵀ * Q * B = Q := by
      rw [← hFD_inv]; exact star_mul_skewDiag_mul_inv_flipTranspose hD.isUnit_det
    have hP : IsAlphaConjSkewPersymmetric p f α P := by
      rw [hB_star_Q, hC, Matrix.map_mul, Matrix.transpose_mul] at heq11
      have hterm1 : Q * D⁻¹ * (D * P) = Q * P := by
        calc Q * D⁻¹ * (D * P) = Q * (D⁻¹ * D) * P := by simp only [Matrix.mul_assoc]
          _ = Q * P := by rw [Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.mul_one]
      have hterm3 : (P.map σ)ᵀ * (D.map σ)ᵀ * Q * B = Q * flipTranspose (P.map σ) := by
        calc (P.map σ)ᵀ * (D.map σ)ᵀ * Q * B
            = (P.map σ)ᵀ * ((D.map σ)ᵀ * Q * B) := by simp only [Matrix.mul_assoc]
          _ = (Q * Q) * (P.map σ)ᵀ * Q := by
                rw [hB_right]
                dsimp only [Q]
                rw [skewDiagMatrix_mul_self, Matrix.one_mul]
          _ = Q * flipTranspose (P.map σ) := by
                dsimp only [Q]
                rw [← skewDiag_mul_transpose_mul_skewDiag]; simp only [Matrix.mul_assoc]; rfl
      rw [hterm1, hterm3] at heq11
      have h2 := congrArg (fun X ↦ Q * X) heq11
      dsimp only [Q] at h2 ⊢
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_zero,
        skewDiagMatrix_mul_self, Matrix.one_mul] at h2
      rw [isAlphaConjSkewPersymmetric_def]
      exact eq_neg_of_add_eq_zero_left (by
        calc P + flipTranspose (P.map σ) + Q * (α.map σ)ᵀ * α
            = flipTranspose (P.map σ) + Q * (α.map σ)ᵀ * α + P := by abel
          _ = 0 := h2)
    refine ⟨D, P, α, hD, hP, Subtype.ext (Units.ext ?_)⟩
    rw [oddBlockElem_val_val, oddBlockMat_eq_reindex_fromBlocks3, ← hC, ← hβ, hFD_inv, ← hM_eq]
    ext a b; simp [M, reidx, Matrix.reindex_apply]
  · rintro ⟨D, P, α, hD, hP, hg⟩
    rw [hg]
    exact (oddBlockElem m p f hD hP).2

end BlockMatrices

section SylowOrder

variable (m p f : ℕ) [Fact p.Prime]

private noncomputable def oddBlockEquiv :
    oddLowerUnitriangularUnitary m p f ≃
      {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) // IsLowerUnitriangular D} ×
      Σ α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)),
        {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) //
          IsAlphaConjSkewPersymmetric p f α P} :=
  Equiv.ofBijective (fun ⟨⟨D, hD⟩, ⟨α, ⟨P, hP⟩⟩⟩ ↦ oddBlockElem m p f hD hP)
    ⟨fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ h ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := oddBlockElem_inj h; rfl,
     fun g ↦ by
      obtain ⟨D, P, α, hD, hP, hg⟩ := (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
      exact ⟨⟨⟨D, hD⟩, ⟨α, ⟨P, hP⟩⟩⟩, Subtype.ext hg.symm⟩⟩ |>.symm

private noncomputable def alphaConjSkewPersymmetricEquiv
    (hf : f ≠ 0) (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) //
      IsAlphaConjSkewPersymmetric p f α P} ≃
      {P₀ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) // IsConjSkewPersymmetric p f P₀} :=
  let P₁ := (exists_isAlphaConjSkewPersymmetric m p f hf α).choose
  have hP₁ : IsAlphaConjSkewPersymmetric p f α P₁ :=
    (exists_isAlphaConjSkewPersymmetric m p f hf α).choose_spec
  { toFun := fun P ↦ ⟨P.1 - P₁, by
      rw [isConjSkewPersymmetric_def, Matrix.map_sub _ (map_sub _), flipTranspose_sub]
      have h1 := (isAlphaConjSkewPersymmetric_def p f α P.1).mp P.2
      have h2 := (isAlphaConjSkewPersymmetric_def p f α P₁).mp hP₁
      exact eq_neg_of_add_eq_zero_right (by
        calc P.1 - P₁ + (flipTranspose (P.1.map (frobeniusConj p f)) -
              flipTranspose (P₁.map (frobeniusConj p f)))
            = (P.1 + flipTranspose (P.1.map (frobeniusConj p f))) -
                (P₁ + flipTranspose (P₁.map (frobeniusConj p f))) := by abel
          _ = 0 := by rw [h1, h2, sub_self])⟩
    invFun := fun P₀ ↦ ⟨P₀.1 + P₁, by
      rw [isAlphaConjSkewPersymmetric_def, Matrix.map_add _ (map_add _), flipTranspose_add]
      calc P₀.1 + P₁ + (flipTranspose (P₀.1.map (frobeniusConj p f)) +
            flipTranspose (P₁.map (frobeniusConj p f)))
          = (P₀.1 + flipTranspose (P₀.1.map (frobeniusConj p f))) +
              (P₁ + flipTranspose (P₁.map (frobeniusConj p f))) := by abel
        _ = -(skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α) := by
            rw [(isConjSkewPersymmetric_def p f P₀.1).mp P₀.2,
              (isAlphaConjSkewPersymmetric_def p f α P₁).mp hP₁]
            simp⟩
    left_inv := fun P ↦ Subtype.ext (sub_add_cancel P.1 P₁)
    right_inv := fun P₀ ↦ Subtype.ext (add_sub_cancel_right P₀.1 P₁) }

/-- **Theorem 3.6 (Order of $\mathcal{S}_{2m+1}$)**: for $q = p^f$ ($f \ne 0$),
$$|\mathcal{S}_{2m+1}| = q^{m(2m+1)}.$$ -/
theorem natCard_oddLowerUnitriangularUnitary (hf : f ≠ 0) :
    Nat.card (oddLowerUnitriangularUnitary m p f) = (p ^ f) ^ (m * (2 * m + 1)) := by
  let _ := Fintype.ofFinite (GaloisField p (f * 2))
  have hcardK : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
    (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  rw [Nat.card_congr (oddBlockEquiv m p f), Nat.card_prod,
    natCard_lowerUnitriangular m (GaloisField p (f * 2)), hcardK, Nat.card_sigma]
  have hfiber : ∀ α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)),
      Nat.card {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) //
        IsAlphaConjSkewPersymmetric p f α P} = (p ^ f) ^ (m ^ 2) := fun α ↦ by
    rw [Nat.card_congr (alphaConjSkewPersymmetricEquiv m p f hf α),
      natCard_isConjSkewPersymmetric m p f hf]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  change ((p ^ f) ^ 2) ^ (m * (m - 1) / 2) *
    Nat.card (Fin 1 → Fin m → GaloisField p (f * 2)) • (p ^ f) ^ (m ^ 2) =
    (p ^ f) ^ (m * (2 * m + 1))
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_one, hcardK, smul_eq_mul,
    ← pow_mul (p ^ f) 2 (m * (m - 1) / 2), ← pow_mul (p ^ f) 2 m, ← pow_add, ← pow_add]
  congr 1
  have hm : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  calc 2 * (m * (m - 1) / 2) + (2 * m + m ^ 2)
      = m * (m - 1) + 2 * m + m ^ 2 := by rw [hm, add_assoc]
    _ = m * (2 * m + 1) := by
        cases m with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **Theorem 3.6 ($p$-group property)**: `oddLowerUnitriangularUnitary m p f` is a $p$-group. -/
theorem isPGroup_oddLowerUnitriangularUnitary :
    IsPGroup p (oddLowerUnitriangularUnitary m p f) := fun g ↦
  ⟨2 * m + 1, oddBlockElem_ext
    (oddLowerUnitriangular_pow_p_pow_eq_one ((mem_oddLowerUnitriangularUnitary_iff).mp g.2))⟩

/-- **Theorem 3.6 (Sylow $p$-subgroup isomorphism)**: for $q = p^f$ ($f \ne 0$),
`oddLowerUnitriangularUnitary m p f` is isomorphic to every Sylow $p$-subgroup of
$\mathrm{U}_{2m+1}(\mathbb{F}_q)$. -/
theorem nonempty_oddLowerUnitriangularUnitary_mulEquiv_sylow
    (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin (2 * m + 1)) (GaloisField p (f * 2)))) :
    Nonempty (oddLowerUnitriangularUnitary m p f ≃* S) := by
  have hp : p.Prime := Fact.out
  let G := Matrix.unitaryGroup (Fin (2 * m + 1)) (GaloisField p (f * 2))
  obtain ⟨eΓ⟩ := nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup (2 * m + 1) p f hf
  let e : antiDiagUnitaryGroup (2 * m + 1) p f ≃* G :=
    eΓ.trans (unitarySubgroupUnitsEquiv
      (M := Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (GaloisField p (f * 2))))
  let P : Subgroup G := (oddLowerUnitriangularUnitary m p f).map e.toMonoidHom
  have hP_iso : oddLowerUnitriangularUnitary m p f ≃* P :=
    (oddLowerUnitriangularUnitary m p f).equivMapOfInjective e.toMonoidHom e.injective
  have hP_pgroup : IsPGroup p P := (isPGroup_oddLowerUnitriangularUnitary m p f).map e.toMonoidHom
  have hP_card : Nat.card P = (p ^ f) ^ (m * (2 * m + 1)) := by
    rw [← Nat.card_congr hP_iso.toEquiv, natCard_oddLowerUnitriangularUnitary m p f hf]
  have hG_card : Nat.card G = (p ^ f) ^ (m * (2 * m + 1)) *
      ∏ i ∈ Finset.Icc 1 (2 * m + 1),
        (if i % 2 = 0 then (p ^ f) ^ i - 1 else (p ^ f) ^ i + 1) := by
    have h := natCard_unitaryGroup (2 * m + 1) p f hf
    have hexp : (2 * m + 1) * (2 * m + 1 - 1) / 2 = m * (2 * m + 1) := by
      rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ (by omega)]
    rwa [hexp] at h
  have hindex_eq : P.index = ∏ i ∈ Finset.Icc 1 (2 * m + 1),
      (if i % 2 = 0 then (p ^ f) ^ i - 1 else (p ^ f) ^ i + 1) := by
    have hmul := P.card_mul_index; rw [hP_card, hG_card] at hmul
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hmul
  have hnot_dvd_prod : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.Icc 1 (2 * m + 1)) →
      ¬ p ∣ ∏ i ∈ s, (if i % 2 = 0 then (p ^ f) ^ i - 1 else (p ^ f) ^ i + 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty]; exact hp.not_dvd_one
    | @insert a s ha ih =>
      intro hs hdvd; rw [Finset.prod_insert ha, hp.dvd_mul] at hdvd
      rcases hdvd with hdvd | hdvd
      · have ha' := Finset.mem_Icc.mp (hs a (Finset.mem_insert_self a s))
        have hp_dvd : p ∣ (p ^ f) ^ a := by
          rw [← pow_mul]; exact dvd_pow_self p (mul_ne_zero hf (by omega))
        have hq_pos : 1 ≤ (p ^ f) ^ a := Nat.one_le_pow _ _ (pow_pos hp.pos f)
        split_ifs at hdvd with heven
        · have h1 := Nat.dvd_sub hp_dvd hdvd
          rw [Nat.sub_sub_self hq_pos] at h1; exact hp.not_dvd_one h1
        · have h1 := Nat.dvd_sub hdvd hp_dvd
          rw [Nat.add_sub_cancel_left] at h1; exact hp.not_dvd_one h1
      · exact ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) hdvd
  exact ⟨hP_iso.trans (Sylow.equiv (hP_pgroup.toSylow
    (hindex_eq ▸ hnot_dvd_prod _ fun _ h ↦ h)) S)⟩

end SylowOrder

end Papers.arxiv_2412_02195

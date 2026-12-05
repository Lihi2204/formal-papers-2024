module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Alen Kushova, Gabriele
   Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani, "Factorizations and fast
   diagonalization for the heat equation", arXiv:2403.07875, https://arxiv.org/abs/2403.07875.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Perfect Shuffle Commutation and Banded LU Factorization

This module formalizes the perfect shuffle commutation of Kronecker products, the resulting
block-diagonal representation of the commuted space-time system matrix, and bandwidth
preservation under LU factorization for the heat equation fast diagonalization framework,
proved under standard Lean axioms.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_07875

/-! ### Perfect Shuffle Matrix -/

/-- The perfect shuffle matrix swapping the space index `ι_s` and time index `ι_t` in a
Kronecker product, defined via the permutation matrix of `Equiv.prodComm ι_s ι_t`. -/
def perfectShuffle (ι_t ι_s R : Type*) [DecidableEq ι_t] [DecidableEq ι_s] [Semiring R] :
    Matrix (ι_s × ι_t) (ι_t × ι_s) R :=
  (Equiv.prodComm ι_s ι_t).toPEquiv.toMatrix

/-- Definitional unfolding of `perfectShuffle` in terms of `Equiv.prodComm`. -/
theorem perfectShuffle_def (ι_t ι_s R : Type*) [DecidableEq ι_t] [DecidableEq ι_s] [Semiring R] :
    perfectShuffle ι_t ι_s R = (Equiv.prodComm ι_s ι_t).toPEquiv.toMatrix :=
  rfl

/-- Entrywise evaluation of `perfectShuffle`. -/
@[simp]
theorem perfectShuffle_apply (ι_t ι_s R : Type*) [DecidableEq ι_t] [DecidableEq ι_s] [Semiring R]
    (p : ι_s × ι_t) (q : ι_t × ι_s) :
    perfectShuffle ι_t ι_s R p q = if q = p.swap then 1 else 0 := by
  simp [perfectShuffle, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Right-orthogonality of the perfect shuffle matrix: `S * Sᵀ = 1`. -/
theorem perfectShuffle_mul_transpose (ι_t ι_s R : Type*) [Fintype ι_t] [Fintype ι_s]
    [DecidableEq ι_t] [DecidableEq ι_s] [Semiring R] :
    perfectShuffle ι_t ι_s R * (perfectShuffle ι_t ι_s R)ᵀ = 1 := by
  ext p p'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, perfectShuffle_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.swap]
  · simp
  · intro q _ hq
    simp [hq]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Left-orthogonality of the perfect shuffle matrix: `Sᵀ * S = 1`. -/
theorem perfectShuffle_transpose_mul (ι_t ι_s R : Type*) [Fintype ι_t] [Fintype ι_s]
    [DecidableEq ι_t] [DecidableEq ι_s] [Semiring R] :
    (perfectShuffle ι_t ι_s R)ᵀ * perfectShuffle ι_t ι_s R = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, perfectShuffle_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single q.swap]
  · simp [eq_comm]
  · intro p _ hp
    have hp' : q ≠ p.swap := fun h ↦ hp (by rw [h, Prod.swap_swap])
    simp [hp']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### Kronecker Commutation and Block Diagonalization -/

/-- Conjugation by the perfect shuffle matrix swaps the factors of a Kronecker product:
`B ⊗ₖ C = S * (C ⊗ₖ B) * Sᵀ`. -/
theorem kronecker_comm_perfectShuffle {ι_t ι_s R : Type*} [Fintype ι_t] [Fintype ι_s]
    [DecidableEq ι_t] [DecidableEq ι_s] [CommSemiring R]
    (C : Matrix ι_t ι_t R) (B : Matrix ι_s ι_s R) :
    B ⊗ₖ C = perfectShuffle ι_t ι_s R * (C ⊗ₖ B) * (perfectShuffle ι_t ι_s R)ᵀ := by
  ext ⟨i_s, i_t⟩ ⟨j_s, j_t⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, perfectShuffle_apply,
    Matrix.kronecker_apply, Prod.swap_prod_mk]
  rw [Finset.sum_eq_single (j_t, j_s)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (i_t, i_s)]
    · simp [mul_comm]
    · intro q _ hq
      simp [hq]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro q _ hq
    simp [hq]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The `i`-th diagonal temporal block `U_tilde_t * A_t * U_t + lam • (U_tilde_t * M_t * U_t)`
appearing in the commuted space-time matrix. -/
def commutedTimeBlock {ι_t R : Type*} [Fintype ι_t] [Ring R]
    (U_t U_tilde_t A_t M_t : Matrix ι_t ι_t R) (lam : R) : Matrix ι_t ι_t R :=
  U_tilde_t * A_t * U_t + lam • (U_tilde_t * M_t * U_t)

/-- Definitional unfolding of `commutedTimeBlock`. -/
theorem commutedTimeBlock_def {ι_t R : Type*} [Fintype ι_t] [Ring R]
    (U_t U_tilde_t A_t M_t : Matrix ι_t ι_t R) (lam : R) :
    commutedTimeBlock U_t U_tilde_t A_t M_t lam =
      U_tilde_t * A_t * U_t + lam • (U_tilde_t * M_t * U_t) :=
  rfl

/-- Entrywise evaluation of `commutedTimeBlock`. -/
@[simp]
theorem commutedTimeBlock_apply {ι_t R : Type*} [Fintype ι_t] [Ring R]
    (U_t U_tilde_t A_t M_t : Matrix ι_t ι_t R) (lam : R) (i j : ι_t) :
    commutedTimeBlock U_t U_tilde_t A_t M_t lam i j =
      (U_tilde_t * A_t * U_t) i j + lam * (U_tilde_t * M_t * U_t) i j :=
  rfl

/-- Conjugating the transformed space-time operator `T` by the perfect shuffle matrix yields a
block-diagonal matrix whose `i`-th diagonal block is `commutedTimeBlock ... (lam i)`. -/
theorem commuted_T_eq_blockDiagonal {ι_t ι_s R : Type*} [Fintype ι_t] [Fintype ι_s]
    [DecidableEq ι_t] [DecidableEq ι_s] [CommRing R]
    (U_t U_tilde_t A_t M_t : Matrix ι_t ι_t R) (lam : ι_s → R) :
    let T : Matrix (ι_t × ι_s) (ι_t × ι_s) R :=
      (U_tilde_t * A_t * U_t) ⊗ₖ (1 : Matrix ι_s ι_s R) +
        (U_tilde_t * M_t * U_t) ⊗ₖ Matrix.diagonal lam
    perfectShuffle ι_t ι_s R * T * (perfectShuffle ι_t ι_s R)ᵀ =
      (Matrix.blockDiagonal (fun i ↦ commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))).submatrix
        Prod.swap Prod.swap := by
  intro T
  have h1 :
      perfectShuffle ι_t ι_s R * T * (perfectShuffle ι_t ι_s R)ᵀ =
        (1 : Matrix ι_s ι_s R) ⊗ₖ (U_tilde_t * A_t * U_t) +
          Matrix.diagonal lam ⊗ₖ (U_tilde_t * M_t * U_t) := by
    dsimp [T]
    rw [Matrix.mul_add, Matrix.add_mul,
      ← kronecker_comm_perfectShuffle (U_tilde_t * A_t * U_t) (1 : Matrix ι_s ι_s R),
      ← kronecker_comm_perfectShuffle (U_tilde_t * M_t * U_t) (Matrix.diagonal lam)]
  rw [h1]
  ext ⟨i_s, i_t⟩ ⟨j_s, j_t⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, commutedTimeBlock_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- When every diagonal block `commutedTimeBlock ... (lam i)` is a unit, the space-time matrix
`T` is a unit and its inverse is obtained by shuffling the block-diagonal inverse. -/
theorem inv_T_via_commuted_blockDiagonal {ι_t ι_s R : Type*} [Fintype ι_t] [Fintype ι_s]
    [DecidableEq ι_t] [DecidableEq ι_s] [CommRing R]
    (U_t U_tilde_t A_t M_t : Matrix ι_t ι_t R) (lam : ι_s → R)
    (h_blocks : ∀ i, IsUnit (commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))) :
    let T : Matrix (ι_t × ι_s) (ι_t × ι_s) R :=
      (U_tilde_t * A_t * U_t) ⊗ₖ (1 : Matrix ι_s ι_s R) +
        (U_tilde_t * M_t * U_t) ⊗ₖ Matrix.diagonal lam
    IsUnit T ∧
      T⁻¹ = (perfectShuffle ι_t ι_s R)ᵀ *
        (Matrix.blockDiagonal
          (fun i ↦ (commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))⁻¹)).submatrix
            Prod.swap Prod.swap *
        perfectShuffle ι_t ι_s R := by
  intro T
  let S := perfectShuffle ι_t ι_s R
  let D : Matrix (ι_s × ι_t) (ι_s × ι_t) R :=
    (Matrix.blockDiagonal (fun i ↦ commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))).submatrix
      Prod.swap Prod.swap
  let D_inv : Matrix (ι_s × ι_t) (ι_s × ι_t) R :=
    (Matrix.blockDiagonal
      (fun i ↦ (commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))⁻¹)).submatrix
        Prod.swap Prod.swap
  have hS1 : S * Sᵀ = 1 := perfectShuffle_mul_transpose ι_t ι_s R
  have hS2 : Sᵀ * S = 1 := perfectShuffle_transpose_mul ι_t ι_s R
  have hD : S * T * Sᵀ = D := commuted_T_eq_blockDiagonal U_t U_tilde_t A_t M_t lam
  have hT_eq : T = Sᵀ * D * S := by
    calc
      T = (Sᵀ * S) * T * (Sᵀ * S) := by rw [hS2, Matrix.one_mul, Matrix.mul_one]
      _ = Sᵀ * (S * T * Sᵀ) * S := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * D * S := by rw [hD]
  have hDD_inv : D * D_inv = 1 := by
    have hprod :
        Matrix.blockDiagonal (fun i ↦ commutedTimeBlock U_t U_tilde_t A_t M_t (lam i)) *
          Matrix.blockDiagonal (fun i ↦ (commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))⁻¹) =
          1 := by
      rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
      congr 1
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h_blocks i))
    dsimp only [D, D_inv]
    rw [← Matrix.submatrix_mul _ _ Prod.swap Prod.swap Prod.swap Prod.swap_bijective, hprod,
      Matrix.submatrix_one Prod.swap Prod.swap_bijective.injective]
  have hD_invD : D_inv * D = 1 := by
    have hprod :
        Matrix.blockDiagonal (fun i ↦ (commutedTimeBlock U_t U_tilde_t A_t M_t (lam i))⁻¹) *
          Matrix.blockDiagonal (fun i ↦ commutedTimeBlock U_t U_tilde_t A_t M_t (lam i)) =
          1 := by
      rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
      congr 1
      funext i
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (h_blocks i))
    dsimp only [D, D_inv]
    rw [← Matrix.submatrix_mul _ _ Prod.swap Prod.swap Prod.swap Prod.swap_bijective, hprod,
      Matrix.submatrix_one Prod.swap Prod.swap_bijective.injective]
  have hTT_inv : T * (Sᵀ * D_inv * S) = 1 := by
    calc
      T * (Sᵀ * D_inv * S) = (Sᵀ * D * S) * (Sᵀ * D_inv * S) := by rw [hT_eq]
      _ = Sᵀ * D * (S * Sᵀ) * D_inv * S := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * (D * D_inv) * S := by rw [hS1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD_inv, Matrix.mul_one, hS2]
  have hT_invT : (Sᵀ * D_inv * S) * T = 1 := by
    calc
      (Sᵀ * D_inv * S) * T = (Sᵀ * D_inv * S) * (Sᵀ * D * S) := by rw [hT_eq]
      _ = Sᵀ * D_inv * (S * Sᵀ) * D * S := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * (D_inv * D) * S := by rw [hS1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_invD, Matrix.mul_one, hS2]
  refine ⟨⟨⟨T, Sᵀ * D_inv * S, hTT_inv, hT_invT⟩, rfl⟩, ?_⟩
  exact Matrix.inv_eq_right_inv hTT_inv

/-! ### Banded Matrices and LU Bandwidth Preservation -/

/-- A square matrix `A` on `Fin n` is banded with bandwidth `b` when all entries at index
distance `|i - j| ≥ b` vanish. -/
def IsBanded {n : ℕ} {R : Type*} [Zero R] (b : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, b ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) → A i j = 0

/-- Characterization of `IsBanded` in terms of entrywise vanishing outside the band. -/
theorem isBanded_iff {n : ℕ} {R : Type*} [Zero R] (b : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsBanded b A ↔ ∀ i j : Fin n, b ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) → A i j = 0 :=
  Iff.rfl

/-- The sum of two banded matrices of bandwidth `b` is banded of bandwidth `b`. -/
theorem isBanded_add {n : ℕ} {R : Type*} [AddZeroClass R] {b : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsBanded b A) (hB : IsBanded b B) :
    IsBanded b (A + B) := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- Scalar multiples of a banded matrix of bandwidth `b` remain banded of bandwidth `b`. -/
theorem isBanded_smul {n : ℕ} {R M : Type*} [Zero M] [SMulZeroClass R M] {b : ℕ}
    (c : R) {A : Matrix (Fin n) (Fin n) M} (hA : IsBanded b A) :
    IsBanded b (c • A) := by
  intro i j hij
  simp [hA i j hij]

/-- When `U_t = U_tilde_t = 1` and `A_t`, `M_t` are banded of bandwidth `b`, the commuted time
block `A_t + lam • M_t` is also banded of bandwidth `b`. -/
theorem isBanded_commutedTimeBlock_LU {n : ℕ} {R : Type*} [Ring R] {b : ℕ}
    {A_t M_t : Matrix (Fin n) (Fin n) R} (lam : R)
    (hA : IsBanded b A_t) (hM : IsBanded b M_t) :
    IsBanded b (commutedTimeBlock (1 : Matrix (Fin n) (Fin n) R) 1 A_t M_t lam) := by
  have h_eq :
      commutedTimeBlock (1 : Matrix (Fin n) (Fin n) R) 1 A_t M_t lam = A_t + lam • M_t := by
    rw [commutedTimeBlock_def, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [h_eq]
  exact isBanded_add hA (isBanded_smul lam hM)

/-- A square matrix on `Fin n` is unit lower triangular if its diagonal entries are `1` and all
strictly upper entries vanish. -/
def IsUnitLowerTriangular {n : ℕ} {R : Type*} [Zero R] [One R]
    (L : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, L i i = 1) ∧ (∀ i j : Fin n, i < j → L i j = 0)

/-- Characterization of `IsUnitLowerTriangular`. -/
theorem isUnitLowerTriangular_iff {n : ℕ} {R : Type*} [Zero R] [One R]
    (L : Matrix (Fin n) (Fin n) R) :
    IsUnitLowerTriangular L ↔ (∀ i, L i i = 1) ∧ (∀ i j : Fin n, i < j → L i j = 0) :=
  Iff.rfl

/-- A square matrix on `Fin n` is upper triangular if all strictly lower entries vanish. -/
def IsUpperTriangular {n : ℕ} {R : Type*} [Zero R]
    (U : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → U i j = 0

/-- Characterization of `IsUpperTriangular`. -/
theorem isUpperTriangular_iff {n : ℕ} {R : Type*} [Zero R]
    (U : Matrix (Fin n) (Fin n) R) :
    IsUpperTriangular U ↔ ∀ i j : Fin n, j < i → U i j = 0 :=
  Iff.rfl

private theorem natAbs_sub_eq_of_le {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  omega

/-- Strong-induction step proving that in an LU factorization `A = L * U` with `IsBanded b A`,
entries of `L` with `b ≤ i - j` and entries of `U` with `b ≤ j - i` vanish. -/
private theorem lu_band_vanish_aux {n : ℕ} {R : Type*} [CommRing R] {b : ℕ} (hb : 1 ≤ b)
    {A L U : Matrix (Fin n) (Fin n) R} (hLU : A = L * U)
    (hL : IsUnitLowerTriangular L) (hU : IsUpperTriangular U)
    (hUdiag : ∀ i, IsUnit (U i i)) (hA : IsBanded b A) :
    ∀ m : ℕ, ∀ i j : Fin n, i.val + j.val = m →
      (b ≤ i.val - j.val → L i j = 0) ∧ (b ≤ j.val - i.val → U i j = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hm
    refine ⟨?_, ?_⟩
    · intro hij
      have hjlt : j < i := by
        rw [Fin.lt_def]
        omega
      have hAij : A i j = 0 := by
        apply hA i j
        rw [natAbs_sub_eq_of_le (le_of_lt hjlt)]
        exact hij
      have hsum : L i j * U j j + ∑ k ∈ Finset.univ.erase j, L i k * U k j = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun k ↦ L i k * U k j) (Finset.mem_univ j),
          ← Matrix.mul_apply, ← hLU, hAij]
      have herase : ∑ k ∈ Finset.univ.erase j, L i k * U k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hLik : L i k = 0 := by
            refine (ih (i.val + k.val) (by omega) i k rfl).1 ?_
            omega
          simp [hLik]
        · simp [hU k j hgt]
      rw [herase, add_zero] at hsum
      obtain ⟨u, hu⟩ := hUdiag j
      have hmul : L i j * (u : R) = 0 := by rwa [hu]
      calc
        L i j = L i j * ((u : R) * ↑u⁻¹) := by simp
        _ = (L i j * (u : R)) * ↑u⁻¹ := by rw [mul_assoc]
        _ = 0 := by simp [hmul]
    · intro hji
      have hilt : i < j := by
        rw [Fin.lt_def]
        omega
      have hAij : A i j = 0 := by
        apply hA i j
        have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
        rw [habs]
        exact hji
      have hsum : L i i * U i j + ∑ k ∈ Finset.univ.erase i, L i k * U k j = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun k ↦ L i k * U k j) (Finset.mem_univ i),
          ← Matrix.mul_apply, ← hLU, hAij]
      have herase : ∑ k ∈ Finset.univ.erase i, L i k * U k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hUkj : U k j = 0 := by
            refine (ih (k.val + j.val) (by omega) k j rfl).2 ?_
            omega
          simp [hUkj]
        · simp [hL.2 i k hgt]
      rw [herase, add_zero, hL.1 i, one_mul] at hsum
      exact hsum

/-- An LU factorization `A = L * U` of a banded matrix `A` (with `1 ≤ b` and invertible diagonal
entries of `U`) preserves the bandwidth `b` in both triangular factors `L` and `U`. -/
theorem lu_preserves_bandwidth {n : ℕ} {R : Type*} [CommRing R] {b : ℕ} (hb : 1 ≤ b)
    {A L U : Matrix (Fin n) (Fin n) R} (hLU : A = L * U)
    (hL : IsUnitLowerTriangular L) (hU : IsUpperTriangular U)
    (hUdiag : ∀ i, IsUnit (U i i)) (hA : IsBanded b A) :
    IsBanded b L ∧ IsBanded b U := by
  have haux := lu_band_vanish_aux hb hLU hL hU hUdiag hA
  refine ⟨?_, ?_⟩
  · intro i j hij
    rcases lt_or_ge i j with hilt | hjle
    · exact hL.2 i j hilt
    · refine (haux (i.val + j.val) i j rfl).1 ?_
      rwa [natAbs_sub_eq_of_le hjle] at hij
  · intro i j hij
    rcases lt_or_ge j i with hjlt | hile
    · exact hU i j hjlt
    · refine (haux (i.val + j.val) i j rfl).2 ?_
      have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
      rwa [habs] at hij

/-- An LU-factored matrix `A = L * U` with unit lower triangular `L` and upper triangular `U`
having invertible diagonal entries is invertible, and forward/backward triangular solves recover
`A⁻¹ *ᵥ y`. -/
theorem lu_triangular_solve_spec {n : ℕ} {R : Type*} [CommRing R]
    {A L U : Matrix (Fin n) (Fin n) R} (hLU : A = L * U)
    (hL : IsUnitLowerTriangular L) (hU : IsUpperTriangular U)
    (hUdiag : ∀ i, IsUnit (U i i)) :
    IsUnit A ∧ ∀ {w y z : Fin n → R}, L *ᵥ w = y → U *ᵥ z = w → z = A⁻¹ *ᵥ y := by
  have hL_tri : Matrix.IsLowerTriangular L := fun _ _ h ↦ hL.2 _ _ h
  have hU_tri : Matrix.IsUpperTriangular U := fun _ _ h ↦ hU _ _ h
  have hdet : A.det = ∏ i : Fin n, U i i := by
    rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL_tri,
      Matrix.det_of_isUpperTriangular hU_tri]
    simp [hL.1]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ hUdiag i
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨hA, ?_⟩
  intro w y z hw hz
  have hAz : A *ᵥ z = y := by
    rw [hLU, ← Matrix.mulVec_mulVec, hz, hw]
  calc
    z = (1 : Matrix (Fin n) (Fin n) R) *ᵥ z := by rw [Matrix.one_mulVec]
    _ = (A⁻¹ * A) *ᵥ z := by rw [Matrix.nonsing_inv_mul A hAd]
    _ = A⁻¹ *ᵥ (A *ᵥ z) := by rw [Matrix.mulVec_mulVec]
    _ = A⁻¹ *ᵥ y := by rw [hAz]

end Papers.arxiv_2403_07875

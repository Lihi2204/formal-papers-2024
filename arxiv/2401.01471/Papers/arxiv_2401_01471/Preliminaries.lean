module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Clark, Pietro Paparella,
   "Polynomials that preserve nonnegative monomial matrices", arXiv:2401.01471,
   https://arxiv.org/abs/2401.01471v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01471.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminary Matrix Identities, Frobenius Normal Form, and Powers of $K_x$

This module formalizes Section 3 of Benjamin J. Clark and Pietro Paparella,
*Polynomials that preserve nonnegative monomial matrices* (`arXiv:2401.01471v1`):

1. **Permutation-diagonal commutation** (Equation `\eqref{jplemma}`):
   $P_\sigma D_x = D_{\sigma(x)} P_\sigma$ and $D_{\sigma(x)} = P_\sigma D_x P_\sigma^\top$.
2. **Variable-size block direct sums** $\bigoplus_{i=1}^k B_i$: compatibility with matrix
   addition, multiplication, powers, polynomial evaluation, diagonal scaling, and entrywise
   nonnegativity.
3. **Frobenius normal form for monomial matrices** (Lemma 3.1,
   Equation `\eqref{fnfmm}`): every monomial matrix $A = D_x P$ of order $n \ge 1$ is
   permutationally similar to a block direct sum $\bigoplus_{i=1}^k D_{y_i} C_{n_i} =
   \bigoplus_{i=1}^k K_{y_i}$ where $1 \le k \le n$ and $y = Q^\top x$.
4. **Arbitrary powers of $K_x$** (Lemma 3.2, Equation `\eqref{Kxpower}`,
   and Remark 3.3):
   $K_x^j = \alpha_x^q \left(\prod_{u=0}^{r-1} D_{\pi^u(x)}\right) C^r = \alpha_x^q K_x^r$ for
   $q = \lfloor j / n \rfloor$ and $r = j \bmod n$.

## Main declarations

* `Papers.arxiv_2401_01471.permMatrix_mul_diagonal`,
  `Papers.arxiv_2401_01471.diagonal_permAct_eq`: Equation `\eqref{jplemma}`.
* `Papers.arxiv_2401_01471.blockPartitionEquiv`,
  `Papers.arxiv_2401_01471.blockPartitionSlice`,
  `Papers.arxiv_2401_01471.blockDirectSum`: variable-size block direct sum $\bigoplus_{i=1}^k B_i$
  and its algebraic API (`aeval_blockDirectSum`, `blockDirectSum_nonneg_iff`,
  `diagonal_mul_blockDirectSum`).
* `Papers.arxiv_2401_01471.exists_permMatrix_frobenius_normal_form`,
  `Papers.arxiv_2401_01471.exists_monomialMatrix_frobenius_normal_form`: Lemma 3.1.
* `Papers.arxiv_2401_01471.prefixDiagProd`,
  `Papers.arxiv_2401_01471.fundamentalMonomial_pow`,
  `Papers.arxiv_2401_01471.fundamentalMonomial_pow_of_lt`,
  `Papers.arxiv_2401_01471.fundamentalMonomial_pow_eq_diagonalProd_pow_smul`: Lemma 3.2 and
  Remark 3.3.

## Source correspondence

* `monomialmatrices.tex` (`arXiv:2401.01471v1`, Section 3,
  lines 138–214):
  - Equation `\eqref{jplemma}` (lines 140–143): `permMatrix_mul_diagonal`,
    `diagonal_permAct_eq`.
  - Lemma 3.1 (`\label{lem:frobenius_normal_form}`, lines 146–171):
    `exists_permMatrix_frobenius_normal_form`, `exists_monomialMatrix_frobenius_normal_form`.
  - Lemma 3.2 (`\label{lem:primpower}`, lines 174–207):
    `prefixDiagProd`, `fundamentalMonomial_pow`.
  - Remark 3.3 (lines 210–214): `fundamentalMonomial_pow_of_lt`,
    `fundamentalMonomial_pow_eq_diagonalProd_pow_smul`.

## Formalization Notes

None for Section 3.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_01471

section PermutationDiagonalCommutation

/-- Equation `\eqref{jplemma}`: $P_\sigma D_x = D_{\sigma(x)} P_\sigma$. -/
theorem permMatrix_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    σ.permMatrix R * Matrix.diagonal x = Matrix.diagonal (permAct σ x) * σ.permMatrix R := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, permMatrix_apply_eq, permAct_apply]
  split_ifs with h
  · subst h
    ring
  · simp

/-- Equation `\eqref{jplemma}` (conjugation form): $D_{\sigma(x)} = P_\sigma D_x P_\sigma^\top$. -/
theorem diagonal_permAct_eq {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    Matrix.diagonal (permAct σ x) = σ.permMatrix R * Matrix.diagonal x * (σ.permMatrix R)ᵀ := by
  rw [permMatrix_mul_diagonal, Matrix.mul_assoc, ← permMatrix_inv_eq_transpose,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, Matrix.mul_one]

end PermutationDiagonalCommutation

section BlockDirectSum

/-- Canonical equivalence between the disjoint union `(Σ i : Fin k, Fin (blockSizes i))` and
`Fin n` given `hsum : ∑ i : Fin k, blockSizes i = n`. -/
def blockPartitionEquiv {k n : ℕ} {blockSizes : Fin k → ℕ}
    (hsum : ∑ i : Fin k, blockSizes i = n) :
    (Σ i : Fin k, Fin (blockSizes i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hsum)

/-- The `i`-th contiguous block slice $y_i \in \alpha^{n_i}$ of a vector $y \in \alpha^n$. -/
def blockPartitionSlice {k n : ℕ} {blockSizes : Fin k → ℕ} {α : Type*}
    (hsum : ∑ i : Fin k, blockSizes i = n) (y : Fin n → α) (i : Fin k) :
    Fin (blockSizes i) → α :=
  fun j ↦ y (blockPartitionEquiv hsum ⟨i, j⟩)

@[simp]
theorem blockPartitionSlice_apply {k n : ℕ} {blockSizes : Fin k → ℕ} {α : Type*}
    (hsum : ∑ i : Fin k, blockSizes i = n) (y : Fin n → α) (i : Fin k)
    (j : Fin (blockSizes i)) :
    blockPartitionSlice hsum y i j = y (blockPartitionEquiv hsum ⟨i, j⟩) := rfl

/-- Variable-size block direct sum $\bigoplus_{i=1}^k B_i \in \mathsf{M}_n(R)$ of square blocks
`B i : Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R` along `blockPartitionEquiv hsum`. -/
def blockDirectSum {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Zero R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.reindex (blockPartitionEquiv hsum) (blockPartitionEquiv hsum)
    (Matrix.of fun p q ↦ if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0)

@[simp]
theorem blockDirectSum_apply_equiv {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Zero R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R)
    (i₁ i₂ : Fin k) (j₁ : Fin (blockSizes i₁)) (j₂ : Fin (blockSizes i₂)) :
    blockDirectSum hsum B (blockPartitionEquiv hsum ⟨i₁, j₁⟩)
        (blockPartitionEquiv hsum ⟨i₂, j₂⟩) =
      if h : i₁ = i₂ then B i₁ j₁ (h ▸ j₂) else 0 := by
  simp [blockDirectSum, Matrix.reindex_apply]

theorem blockDirectSum_one {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Zero R] [One R]
    (hsum : ∑ i : Fin k, blockSizes i = n) :
    blockDirectSum hsum
        (fun i : Fin k ↦ (1 : Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R)) = 1 := by
  let e := blockPartitionEquiv hsum
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  simp only [e, blockDirectSum, Matrix.reindex_apply, Matrix.one_apply,
    (blockPartitionEquiv hsum).injective.eq_iff, Sigma.mk.injEq]
  by_cases hi : i₁ = i₂
  · subst hi
    simp
  · simp [hi]

theorem blockDirectSum_add {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [AddZeroClass R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (A B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    blockDirectSum hsum (fun i ↦ A i + B i) =
      blockDirectSum hsum A + blockDirectSum hsum B := by
  let e := blockPartitionEquiv hsum
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  dsimp only [e]
  simp only [Matrix.add_apply, blockDirectSum_apply_equiv]
  split_ifs <;> simp

theorem blockDirectSum_smul {k n : ℕ} {blockSizes : Fin k → ℕ} {S R : Type*}
    [Zero R] [SMulZeroClass S R] (hsum : ∑ i : Fin k, blockSizes i = n) (c : S)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    blockDirectSum hsum (fun i ↦ c • B i) = c • blockDirectSum hsum B := by
  let e := blockPartitionEquiv hsum
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  dsimp only [e]
  simp only [Matrix.smul_apply, blockDirectSum_apply_equiv]
  split_ifs <;> simp

theorem blockDirectSum_mul {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Semiring R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (A B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    blockDirectSum hsum (fun i ↦ A i * B i) =
      blockDirectSum hsum A * blockDirectSum hsum B := by
  let e := blockPartitionEquiv hsum
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  dsimp only [e]
  rw [blockDirectSum_apply_equiv, Matrix.mul_apply,
    ← Equiv.sum_comp (blockPartitionEquiv hsum), Fintype.sum_sigma]
  simp only [blockDirectSum_apply_equiv]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceDIte, Matrix.mul_apply]
    rw [Finset.sum_eq_single i₁
      (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · rw [dite_eq_right fun h ↦ absurd h hi]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi1 : i₁ = i
    · subst hi1
      simp [hi]
    · simp [hi1]

theorem blockDirectSum_pow {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Semiring R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) (m : ℕ) :
    blockDirectSum hsum B ^ m = blockDirectSum hsum (fun i ↦ B i ^ m) := by
  induction m with
  | zero => rw [pow_zero, ← blockDirectSum_one hsum]; simp
  | succ m ih =>
    rw [pow_succ, ih, ← blockDirectSum_mul]
    simp only [pow_succ]

/-- Polynomial evaluation distributes blockwise across `blockDirectSum`. -/
theorem aeval_blockDirectSum {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [CommRing R]
    (hsum : ∑ i : Fin k, blockSizes i = n)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) (p : R[X]) :
    Polynomial.aeval (blockDirectSum hsum B) p =
      blockDirectSum hsum (fun i ↦ Polynomial.aeval (B i) p) := by
  let e := blockPartitionEquiv hsum
  have hsum_range : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, p.coeff m • blockDirectSum hsum B ^ m) =
        blockDirectSum hsum (fun i ↦ ∑ m ∈ Finset.range N, p.coeff m • B i ^ m) := by
    intro N
    induction N with
    | zero =>
      ext a b
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
      dsimp only [e]
      simp [blockDirectSum_apply_equiv]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, blockDirectSum_pow, ← blockDirectSum_smul,
        ← blockDirectSum_add]
      congr 1
      ext i
      rw [Finset.sum_range_succ]
  rw [Polynomial.aeval_eq_sum_range, hsum_range]
  congr 1
  ext i
  rw [Polynomial.aeval_eq_sum_range]

/-- Left multiplication of `blockDirectSum hsum B` by `Matrix.diagonal y` multiplies each block
`B i` on the left by `Matrix.diagonal (blockPartitionSlice hsum y i)`. -/
theorem diagonal_mul_blockDirectSum {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*} [Semiring R]
    (hsum : ∑ i : Fin k, blockSizes i = n) (y : Fin n → R)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    Matrix.diagonal y * blockDirectSum hsum B =
      blockDirectSum hsum (fun i ↦ Matrix.diagonal (blockPartitionSlice hsum y i) * B i) := by
  let e := blockPartitionEquiv hsum
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  dsimp only [e]
  simp only [Matrix.diagonal_mul, blockDirectSum_apply_equiv, blockPartitionSlice_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- A block direct sum is entrywise nonnegative if and only if every diagonal block is entrywise
nonnegative. -/
theorem blockDirectSum_nonneg_iff {k n : ℕ} {blockSizes : Fin k → ℕ} {R : Type*}
    [Zero R] [Preorder R] (hsum : ∑ i : Fin k, blockSizes i = n)
    (B : ∀ i : Fin k, Matrix (Fin (blockSizes i)) (Fin (blockSizes i)) R) :
    (∀ a b, 0 ≤ blockDirectSum hsum B a b) ↔ ∀ i j₁ j₂, 0 ≤ B i j₁ j₂ := by
  let e := blockPartitionEquiv hsum
  constructor
  · intro h i j₁ j₂
    have h1 := h (e ⟨i, j₁⟩) (e ⟨i, j₂⟩)
    rw [blockDirectSum_apply_equiv] at h1
    simpa using h1
  · intro h a b
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
    rw [blockDirectSum_apply_equiv]
    split_ifs with hi
    · exact h _ _ _
    · exact le_rfl

end BlockDirectSum

section FrobeniusNormalForm

private lemma exists_pos_pow_apply_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ d : ℕ, 0 < d ∧ (σ ^ d) x = x := by
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (n + 1) ↦ (σ ^ (j : ℕ)) x) hlt
  rcases lt_trichotomy (a : ℕ) (b : ℕ) with h1 | h2 | h3
  · refine ⟨(b : ℕ) - (a : ℕ), by omega, ?_⟩
    have hpow : (σ ^ ((a : ℕ) + ((b : ℕ) - (a : ℕ)))) x = (σ ^ (a : ℕ)) x := by
      rw [Nat.add_sub_of_le h1.le]; exact heq.symm
    rw [pow_add, Equiv.Perm.mul_apply] at hpow
    exact (σ ^ (a : ℕ)).injective hpow
  · exact absurd (Fin.ext h2) hab
  · refine ⟨(a : ℕ) - (b : ℕ), by omega, ?_⟩
    have hpow : (σ ^ ((b : ℕ) + ((a : ℕ) - (b : ℕ)))) x = (σ ^ (b : ℕ)) x := by
      rw [Nat.add_sub_of_le h3.le]; exact heq
    rw [pow_add, Equiv.Perm.mul_apply] at hpow
    exact (σ ^ (b : ℕ)).injective hpow

private noncomputable def cycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ := by
  classical exact Nat.find (exists_pos_pow_apply_eq σ x)

private lemma cycleLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < cycleLen σ x := by
  classical exact (Nat.find_spec (exists_pos_pow_apply_eq σ x)).1

private lemma pow_cycleLen_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (σ ^ cycleLen σ x) x = x := by
  classical exact (Nat.find_spec (exists_pos_pow_apply_eq σ x)).2

private lemma cycleLen_le_of_pos_pow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {k : ℕ} (hk0 : 0 < k) (hk : (σ ^ k) x = x) : cycleLen σ x ≤ k := by
  classical exact Nat.find_min' (exists_pos_pow_apply_eq σ x) ⟨hk0, hk⟩

private lemma pow_mod_cycleLen_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    (σ ^ (m % cycleLen σ x)) x = (σ ^ m) x := by
  set d := cycleLen σ x
  have hd_apply : (σ ^ d) x = x := pow_cycleLen_apply σ x
  have hdiv : ∀ q : ℕ, (σ ^ (d * q + m % d)) x = (σ ^ (m % d)) x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show d * (q + 1) + m % d = (d * q + m % d) + d by ring, pow_add,
        Equiv.Perm.mul_apply, hd_apply, ih]
  conv_rhs => rw [← Nat.div_add_mod m d]
  exact (hdiv (m / d)).symm

private lemma zpow_emod_cycleLen_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (z : ℤ) :
    (σ ^ (z % (cycleLen σ x : ℤ)).toNat) x = (σ ^ z) x := by
  set d := cycleLen σ x
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (cycleLen_pos σ x)
  have hmod_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z hd_pos.ne'
  have hz_eq : ((z % (d : ℤ)).toNat : ℤ) + (d : ℤ) * (z / (d : ℤ)) = z := by
    rw [Int.toNat_of_nonneg hmod_nonneg, add_comm, Int.mul_ediv_add_emod]
  have hd_zpow : (σ ^ (d : ℤ)) x = x := by
    rw [zpow_natCast]; exact pow_cycleLen_apply σ x
  have hd_neg_zpow : (σ ^ (-(d : ℤ))) x = x := by
    rw [zpow_neg, zpow_natCast]
    exact (σ ^ d).symm_apply_eq.mpr (pow_cycleLen_apply σ x).symm
  have hmul : ∀ q : ℤ, (σ ^ ((d : ℤ) * q)) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hd_zpow, ih]
    | pred q ih =>
      rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
      have hsub : (σ ^ (-(d : ℤ))) x = x := hd_neg_zpow
      rw [zpow_neg] at hsub
      rw [hsub, ih]
  conv_rhs => rw [← hz_eq]
  rw [zpow_add, Equiv.Perm.mul_apply, hmul (z / (d : ℤ)), zpow_natCast]

private lemma cycle_orbit_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.Bijective
      (fun j : Fin (cycleLen σ x) ↦
        (⟨(σ ^ (j : ℕ)) x, Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl σ x)⟩ :
          {z : Fin n // σ.SameCycle x z})) := by
  set d := cycleLen σ x
  constructor
  · intro a b hab
    have heq : (σ ^ (a : ℕ)) x = (σ ^ (b : ℕ)) x := congrArg Subtype.val hab
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with h1 | h2 | h3
    · exfalso
      have hpow : (σ ^ ((a : ℕ) + ((b : ℕ) - (a : ℕ)))) x = (σ ^ (a : ℕ)) x := by
        rw [Nat.add_sub_of_le h1.le]; exact heq.symm
      rw [pow_add, Equiv.Perm.mul_apply] at hpow
      have hmin : (σ ^ ((b : ℕ) - (a : ℕ))) x = x := (σ ^ (a : ℕ)).injective hpow
      have hle := cycleLen_le_of_pos_pow_apply σ x (by omega) hmin
      have ha_lt : (a : ℕ) < d := a.isLt
      have hb_lt : (b : ℕ) < d := b.isLt
      omega
    · exact Fin.ext h2
    · exfalso
      have hpow : (σ ^ ((b : ℕ) + ((a : ℕ) - (b : ℕ)))) x = (σ ^ (b : ℕ)) x := by
        rw [Nat.add_sub_of_le h3.le]; exact heq
      rw [pow_add, Equiv.Perm.mul_apply] at hpow
      have hmin : (σ ^ ((a : ℕ) - (b : ℕ))) x = x := (σ ^ (b : ℕ)).injective hpow
      have hle := cycleLen_le_of_pos_pow_apply σ x (by omega) hmin
      have ha_lt : (a : ℕ) < d := a.isLt
      have hb_lt : (b : ℕ) < d := b.isLt
      omega
  · rintro ⟨z, i, rfl⟩
    have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (cycleLen_pos σ x)
    have hlt_int : i % (d : ℤ) < d := Int.emod_lt_of_pos i hd_pos
    have hlt : (i % (d : ℤ)).toNat < d :=
      (Int.toNat_lt (Int.emod_nonneg i hd_pos.ne')).mpr hlt_int
    refine ⟨⟨(i % (d : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
    exact zpow_emod_cycleLen_apply σ x i

private lemma finRotate_val_eq {m : ℕ} (j : Fin m) :
    (finRotate m j : ℕ) = ((j : ℕ) + 1) % m := by
  rcases m with _ | d
  · exact Fin.elim0 j
  · rw [finRotate_apply, Fin.val_add, Fin.val_one']
    simp [Nat.add_mod_mod]

private lemma pow_finRotate_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (j : Fin (cycleLen σ x)) :
    σ ((σ ^ (j : ℕ)) x) = (σ ^ ((finRotate (cycleLen σ x) j : ℕ))) x := by
  rw [finRotate_val_eq, pow_mod_cycleLen_apply, pow_succ', Equiv.Perm.mul_apply]

/-- **Frobenius normal form for permutation matrices** (Lemma 3.1, permutation case): for any
`σ : Equiv.Perm (Fin n)` with `0 < n`, there exist `k` (`1 ≤ k ≤ n`), positive block sizes
`blockSizes : Fin k → ℕ` summing to `n`, and a permutation `γ : Equiv.Perm (Fin n)` such that
`Qᵀ * σ.permMatrix R * Q = ⨁_{i=1}^k C_{n_i}` where `Q = γ.permMatrix R`. -/
theorem exists_permMatrix_frobenius_normal_form {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin n)) :
    ∃ (k : ℕ) (_ : 1 ≤ k ∧ k ≤ n) (blockSizes : Fin k → ℕ)
      (_ : ∀ i, 1 ≤ blockSizes i) (hsum : ∑ i : Fin k, blockSizes i = n)
      (γ : Equiv.Perm (Fin n)),
      (γ.permMatrix R)ᵀ * σ.permMatrix R * γ.permMatrix R =
        blockDirectSum hsum (fun i ↦ cyclicPermMatrix R (blockSizes i)) := by
  classical
  let s := Equiv.Perm.SameCycle.setoid σ
  let QOrb := Quotient s
  let k := Fintype.card QOrb
  let eOrb : QOrb ≃ Fin k := Fintype.equivFin QOrb
  let blockSizes : Fin k → ℕ := fun i ↦ cycleLen σ (eOrb.symm i).out
  have hblocks_pos : ∀ i : Fin k, 1 ≤ blockSizes i := fun i ↦ cycleLen_pos σ _
  let φ : (Σ i : Fin k, Fin (blockSizes i)) → Fin n :=
    fun p ↦ (σ ^ (p.2 : ℕ)) (eOrb.symm p.1).out
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hsame : σ.SameCycle (eOrb.symm i₁).out (eOrb.symm i₂).out := by
        have h1 : σ.SameCycle (eOrb.symm i₁).out (φ ⟨i₁, j₁⟩) :=
          Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl σ _)
        have h2 : σ.SameCycle (eOrb.symm i₂).out (φ ⟨i₂, j₂⟩) :=
          Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl σ _)
        exact h1.trans (heq ▸ h2.symm)
      have hi : i₁ = i₂ := eOrb.symm.injective
        (Quotient.out_equiv_out.mp (by exact hsame))
      subst hi
      have hj := (cycle_orbit_bijective σ (eOrb.symm i₁).out).1 (Subtype.ext heq)
      exact Sigma.ext rfl (heq_of_eq hj)
    · intro z
      let i : Fin k := eOrb (Quotient.mk s z)
      have hsame : σ.SameCycle (eOrb.symm i).out z := by
        have hmk : Quotient.mk s (eOrb.symm i).out = Quotient.mk s z := by
          simp [i]
        exact Quotient.exact hmk
      obtain ⟨j, hj⟩ := (cycle_orbit_bijective σ (eOrb.symm i).out).2 ⟨z, hsame⟩
      exact ⟨⟨i, j⟩, congrArg Subtype.val hj⟩
  let eφ : (Σ i : Fin k, Fin (blockSizes i)) ≃ Fin n := Equiv.ofBijective φ hφ_bij
  have hsum : ∑ i : Fin k, blockSizes i = n := by
    calc ∑ i : Fin k, blockSizes i
        = Fintype.card (Σ i : Fin k, Fin (blockSizes i)) := by simp
      _ = Fintype.card (Fin n) := Fintype.card_congr eφ
      _ = n := Fintype.card_fin n
  have hk_ge : 1 ≤ k := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty QOrb := Nonempty.map (Quotient.mk s) ‹Nonempty (Fin n)›
    exact Fintype.card_pos
  have hk_le : k ≤ n := by
    calc k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, blockSizes i := Finset.sum_le_sum fun i _ ↦ hblocks_pos i
      _ = n := hsum
  let γ : Equiv.Perm (Fin n) := eφ.symm.trans (blockPartitionEquiv hsum)
  refine ⟨k, ⟨hk_ge, hk_le⟩, blockSizes, hblocks_pos, hsum, γ, ?_⟩
  rw [← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul]
  let e := blockPartitionEquiv hsum
  ext a b
  rw [permMatrix_apply_eq]
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
  have hconj : (γ * (σ * γ⁻¹)) (e ⟨i₁, j₁⟩) = e ⟨i₁, finRotate (blockSizes i₁) j₁⟩ := by
    simp only [γ, e, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have hstep : σ (eφ ⟨i₁, j₁⟩) = eφ ⟨i₁, finRotate (blockSizes i₁) j₁⟩ :=
      pow_finRotate_apply σ (eOrb.symm i₁).out j₁
    rw [hstep, Equiv.symm_apply_apply]
  rw [hconj]
  dsimp only [e]
  rw [blockDirectSum_apply_equiv]
  simp only [(blockPartitionEquiv hsum).injective.eq_iff, Sigma.mk.injEq]
  by_cases hi : i₁ = i₂
  · subst hi
    simp [cyclicPermMatrix_apply]
  · simp [hi]

/-- **Lemma 3.1 (`\label{lem:frobenius_normal_form}`, Equation `\eqref{fnfmm}`)**: Frobenius normal
form for monomial matrices. If $A = D_x P_\sigma$ of order $n \ge 1$, then there exist a
permutation matrix $Q = P_\gamma$ and block sizes $n_1, \ldots, n_k \ge 1$ ($1 \le k \le n$,
$\sum_{i=1}^k n_i = n$) such that
$$Q^\top A Q = \bigoplus_{i=1}^k D_{y_i} C_{n_i} = \bigoplus_{i=1}^k K_{y_i},$$
where $y = Q^\top x$ and $y_i \in R^{n_i}$ is the $i$-th block slice of $y$. -/
theorem exists_monomialMatrix_frobenius_normal_form {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    ∃ (k : ℕ) (_ : 1 ≤ k ∧ k ≤ n) (blockSizes : Fin k → ℕ)
      (_ : ∀ i, 1 ≤ blockSizes i) (hsum : ∑ i : Fin k, blockSizes i = n)
      (γ : Equiv.Perm (Fin n)),
      let Q := γ.permMatrix R
      let y := Qᵀ *ᵥ x
      Qᵀ * (Matrix.diagonal x * σ.permMatrix R) * Q =
        blockDirectSum hsum (fun i ↦ fundamentalMonomial R (blockPartitionSlice hsum y i)) := by
  obtain ⟨k, hk, blockSizes, hblocks_pos, hsum, γ, hperm⟩ :=
    exists_permMatrix_frobenius_normal_form hn R σ
  refine ⟨k, hk, blockSizes, hblocks_pos, hsum, γ, ?_⟩
  dsimp only
  let Q := γ.permMatrix R
  have hQQ : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [← permMatrix_inv_eq_transpose, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hy : Qᵀ *ᵥ x = permAct γ⁻¹ x := by
    dsimp only [Q]
    rw [← permMatrix_inv_eq_transpose, permMatrix_mulVec_eq_permAct]
  have hQDQ : Qᵀ * Matrix.diagonal x * Q = Matrix.diagonal (Qᵀ *ᵥ x) := by
    rw [hy, diagonal_permAct_eq γ⁻¹ x]
    dsimp only [Q]
    rw [permMatrix_inv_eq_transpose, Matrix.transpose_transpose]
  calc Qᵀ * (Matrix.diagonal x * σ.permMatrix R) * Q
      = (Qᵀ * Matrix.diagonal x) * (1 * (σ.permMatrix R * Q)) := by
          simp only [one_mul, Matrix.mul_assoc]
    _ = (Qᵀ * Matrix.diagonal x) * ((Q * Qᵀ) * (σ.permMatrix R * Q)) := by rw [hQQ]
    _ = (Qᵀ * Matrix.diagonal x * Q) * (Qᵀ * σ.permMatrix R * Q) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (Qᵀ *ᵥ x) *
          blockDirectSum hsum (fun i ↦ cyclicPermMatrix R (blockSizes i)) := by
          rw [hQDQ, hperm]
    _ = blockDirectSum hsum
          (fun i ↦ fundamentalMonomial R (blockPartitionSlice hsum (Qᵀ *ᵥ x) i)) := by
          rw [diagonal_mul_blockDirectSum]
          rfl

/-- **Lemma 3.1 (`\label{lem:frobenius_normal_form}`, `A ∈ \mathsf{GP}_n` form)**: if
`A : Matrix (Fin n) (Fin n) R` (`0 < n`) is a monomial matrix (`IsMonomialMatrix A`), then there
exist a permutation matrix `Q = γ.permMatrix R`, block sizes `n_1, ..., n_k ≥ 1`, and a vector
`x : Fin n → R` with `A = D_x P` such that `Qᵀ * A * Q = ⨁_{i=1}^k K_{y_i}` where `y = Qᵀ *ᵥ x`.
-/
theorem IsMonomialMatrix.exists_frobenius_normal_form {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsMonomialMatrix A) :
    ∃ (x : Fin n → R) (k : ℕ) (_ : 1 ≤ k ∧ k ≤ n) (blockSizes : Fin k → ℕ)
      (_ : ∀ i, 1 ≤ blockSizes i) (hsum : ∑ i : Fin k, blockSizes i = n)
      (γ : Equiv.Perm (Fin n)),
      let Q := γ.permMatrix R
      let y := Qᵀ *ᵥ x
      Qᵀ * A * Q =
        blockDirectSum hsum (fun i ↦ fundamentalMonomial R (blockPartitionSlice hsum y i)) := by
  rcases hA with ⟨x, σ, _, rfl⟩
  obtain ⟨k, hk, blockSizes, hblocks_pos, hsum, γ, hfnf⟩ :=
    exists_monomialMatrix_frobenius_normal_form hn x σ
  exact ⟨x, k, hk, blockSizes, hblocks_pos, hsum, γ, hfnf⟩

end FrobeniusNormalForm

section FundamentalMonomialPowers

/-- Prefix product of rotated diagonal matrices $\prod_{u=0}^{r-1} D_{\pi^u(x)}$ appearing in
Lemma 3.2. -/
def prefixDiagProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (r : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i : Fin n ↦ ∏ u ∈ Finset.range r, x ((finRotate n ^ u) i))

theorem prefixDiagProd_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (r : ℕ) :
    prefixDiagProd x r =
      Matrix.diagonal (fun i : Fin n ↦ ∏ u ∈ Finset.range r, x ((finRotate n ^ u) i)) := rfl

@[simp]
theorem prefixDiagProd_zero {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    prefixDiagProd x 0 = 1 := by
  ext i j
  simp [prefixDiagProd, Matrix.one_apply, Matrix.diagonal_apply]

theorem prefixDiagProd_succ {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (r : ℕ) :
    prefixDiagProd x (r + 1) =
      prefixDiagProd x r * Matrix.diagonal (permAct (finRotate n ^ r) x) := by
  rw [prefixDiagProd_def, prefixDiagProd_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [Finset.prod_range_succ, permAct_apply]

private lemma cyclicPermMatrix_pow_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) (r : ℕ) :
    (cyclicPermMatrix R n) ^ r * Matrix.diagonal x =
      Matrix.diagonal (permAct (finRotate n ^ r) x) * (cyclicPermMatrix R n) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, cyclicPermMatrix_def,
      permMatrix_mul_diagonal, Matrix.mul_assoc, ← cyclicPermMatrix_def]
    congr 2

/-- Iterating `finRotate n` `u` times shifts index `i` by `u` modulo `n`. -/
theorem finRotate_pow_apply_eq_add {n : ℕ} (u : ℕ) (i : Fin n) :
    ((finRotate n ^ u) i : ℕ) = ((i : ℕ) + u) % n := by
  induction u with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ u ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq, ih, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, ← add_assoc]

private lemma permMatrix_pow {n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (σ.permMatrix R) ^ k = (σ ^ k).permMatrix R := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ih, ← Matrix.permMatrix_mul, ← pow_succ]

/-- Entry formula for powers of the cyclic permutation matrix $C_n^s$. -/
theorem cyclicPermMatrix_pow_apply (R : Type*) [Semiring R] {n : ℕ} (s : ℕ) (i j : Fin n) :
    ((cyclicPermMatrix R n) ^ s) i j = if (finRotate n ^ s) i = j then 1 else 0 := by
  rw [cyclicPermMatrix_def, permMatrix_pow, permMatrix_apply_eq]

private lemma cyclicPermMatrix_pow_self {n : ℕ} (R : Type*) [Semiring R] :
    (cyclicPermMatrix R n) ^ n = 1 := by
  rw [cyclicPermMatrix_def, permMatrix_pow, ← Matrix.permMatrix_one]
  congr 1
  ext i
  rw [finRotate_pow_apply_eq_add n i, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt,
    Equiv.Perm.coe_one, id_eq]

private lemma prefixDiagProd_self {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    prefixDiagProd x n = diagonalProd x • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [prefixDiagProd_def]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [mul_one, diagonalProd_def, ← Fin.prod_univ_eq_prod_range]
    let eShift : Fin n ≃ Fin n :=
      { toFun := fun u ↦ (finRotate n ^ (u : ℕ)) i
        invFun := fun k ↦ ⟨((k : ℕ) + (n - (i : ℕ))) % n, Nat.mod_lt _ i.pos⟩
        left_inv := fun u ↦ by
          ext
          dsimp only
          rw [finRotate_pow_apply_eq_add (u : ℕ) i]
          have h1 : (((i : ℕ) + (u : ℕ)) % n + (n - (i : ℕ))) % n =
              ((i : ℕ) + (u : ℕ) + (n - (i : ℕ))) % n := Nat.mod_add_mod _ _ _
          rw [h1, show (i : ℕ) + (u : ℕ) + (n - (i : ℕ)) = (u : ℕ) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
        right_inv := fun k ↦ by
          ext
          dsimp only
          rw [finRotate_pow_apply_eq_add]
          have h1 : ((i : ℕ) + ((k : ℕ) + (n - (i : ℕ))) % n) % n =
              ((i : ℕ) + ((k : ℕ) + (n - (i : ℕ)))) % n := Nat.add_mod_mod _ _ _
          rw [h1, show (i : ℕ) + ((k : ℕ) + (n - (i : ℕ))) = (k : ℕ) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    exact Equiv.prod_comp eShift x
  · rw [mul_zero]

/-- **Lemma 3.2 (`\label{lem:primpower}`, Equation `\eqref{Kxpower}`)**: for any $x \in R^n$ and
$j \in \mathbb{N}$, with $q = \lfloor j / n \rfloor$ and $r = j \bmod n$,
$$K_x^j = \alpha_x^q \left(\prod_{u=0}^{r-1} D_{\pi^u(x)}\right) C_n^r.$$ -/
theorem fundamentalMonomial_pow {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (j : ℕ) :
    (fundamentalMonomial R x) ^ j =
      diagonalProd x ^ (j / n) • (prefixDiagProd x (j % n) * (cyclicPermMatrix R n) ^ (j % n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  induction j with
  | zero =>
    simp [Nat.zero_div, Nat.zero_mod]
  | succ l ih =>
    have hr_lt : l % n < n := Nat.mod_lt l hn
    have hstep : (fundamentalMonomial R x) ^ (l + 1) =
        diagonalProd x ^ (l / n) •
          (prefixDiagProd x (l % n + 1) * (cyclicPermMatrix R n) ^ (l % n + 1)) := by
      calc (fundamentalMonomial R x) ^ (l + 1)
          = (fundamentalMonomial R x) ^ l * fundamentalMonomial R x := pow_succ _ l
        _ = (diagonalProd x ^ (l / n) •
              (prefixDiagProd x (l % n) * (cyclicPermMatrix R n) ^ (l % n))) *
              (Matrix.diagonal x * cyclicPermMatrix R n) := by rw [ih, fundamentalMonomial_def]
        _ = diagonalProd x ^ (l / n) •
              (prefixDiagProd x (l % n) * ((cyclicPermMatrix R n) ^ (l % n) * Matrix.diagonal x) *
                cyclicPermMatrix R n) := by
              rw [smul_mul_assoc]
              congr 1
              simp only [Matrix.mul_assoc]
        _ = diagonalProd x ^ (l / n) •
              ((prefixDiagProd x (l % n) * Matrix.diagonal (permAct (finRotate n ^ (l % n)) x)) *
                ((cyclicPermMatrix R n) ^ (l % n) * cyclicPermMatrix R n)) := by
              rw [cyclicPermMatrix_pow_mul_diagonal]
              simp only [Matrix.mul_assoc]
        _ = diagonalProd x ^ (l / n) •
              (prefixDiagProd x (l % n + 1) * (cyclicPermMatrix R n) ^ (l % n + 1)) := by
              rw [← prefixDiagProd_succ, ← pow_succ]
    rw [hstep]
    by_cases hr1 : l % n + 1 < n
    · have hl1 : l + 1 = n * (l / n) + (l % n + 1) := by
        have := Nat.div_add_mod l n
        omega
      have hdiv : (l + 1) / n = l / n := by
        rw [hl1, Nat.mul_add_div hn, Nat.div_eq_of_lt hr1, add_zero]
      have hmod : (l + 1) % n = l % n + 1 := by
        rw [hl1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
      rw [hdiv, hmod]
    · have hr_eq : l % n + 1 = n := by omega
      have hl1 : l + 1 = (l / n + 1) * n := by
        have hdm := Nat.div_add_mod l n
        nlinarith
      have hdiv : (l + 1) / n = l / n + 1 := by
        rw [hl1, Nat.mul_div_cancel _ hn]
      have hmod : (l + 1) % n = 0 := by
        rw [hl1, Nat.mul_mod_left]
      rw [hdiv, hmod, hr_eq, prefixDiagProd_self, cyclicPermMatrix_pow_self, Matrix.mul_one,
        prefixDiagProd_zero, pow_zero, Matrix.mul_one, smul_smul, ← pow_succ]

/-- Remark 3.3 (first part): if $0 \le r < n$, then
$K_x^r = \left(\prod_{u=0}^{r-1} D_{\pi^u(x)}\right) C_n^r$. -/
theorem fundamentalMonomial_pow_of_lt {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    {r : ℕ} (hr : r < n) :
    (fundamentalMonomial R x) ^ r = prefixDiagProd x r * (cyclicPermMatrix R n) ^ r := by
  rw [fundamentalMonomial_pow, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_smul]

/-- Remark 3.3 (second part): for any $j \in \mathbb{N}$, $q = \lfloor j / n \rfloor$, and
$r = j \bmod n$, $K_x^j = \alpha_x^q K_x^r$. -/
theorem fundamentalMonomial_pow_eq_diagonalProd_pow_smul {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) (j : ℕ) :
    (fundamentalMonomial R x) ^ j =
      diagonalProd x ^ (j / n) • (fundamentalMonomial R x) ^ (j % n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  rw [fundamentalMonomial_pow x j, ← fundamentalMonomial_pow_of_lt x (Nat.mod_lt j hn)]

end FundamentalMonomialPowers

end Papers.arxiv_2401_01471

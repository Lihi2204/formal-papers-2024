module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Finite Non-Commutative Hungry Toda-II System and Generalized Block qd-Algorithm

This module formalizes the finite-dimensional truncation of the discrete non-commutative hungry
Toda-II lattice over an arbitrary associative ring, its Lax and generalized block `LR` operator
factorizations, characteristic-polynomial invariance of the flattened block spectral matrices,
the generalized block qd-algorithm (inner sweep and outer multi-step iteration) with exact
soundness and uniqueness, and the two block-matrix numerical examples from `arXiv:2404.13492v1`.

## Main declarations

* `IsFiniteHungryTodaII`: the finite non-commutative hungry Toda-II system with zero
  boundary conditions over an arbitrary ring `R`.
* `blockSuperShift`, `blockSubShift`: the `n × n` superdiagonal and subdiagonal
  shift matrices `Λ` and `Λᵀ`.
* `finiteTodaR`, `finiteTodaL`, `finiteTodaLInv`: the truncated spectral
  factors `ℛ_n^(α)`, `ℒ_n^(α)`, and the explicit truncated Neumann inverse `(ℒ_n^(α))⁻¹` over
  any ring `R`.
* `finiteTodaLProd`, `finiteTodaJ`, `finiteTodaP`, `finiteTodaQ`:
  the `θ`-step lower-bidiagonal product, the banded block lower Hessenberg spectral matrix
  `𝒥_n^(α)`, and the cumulative similarity and power factors `P_n^(α)` and `Q_n^(α)`.
* `finiteTodaR_mul_finiteTodaL_iff`, `IsFiniteHungryTodaII.finiteTodaJ_succ`,
  `IsFiniteHungryTodaII.finiteTodaJ_add_theta`,
  `IsFiniteHungryTodaII.finiteTodaJ_eq_conj_finiteTodaP`,
  `IsFiniteHungryTodaII.finiteTodaJ_zero_pow`: Lax compatibility, similarity evolution,
  generalized block `LR` flip, bandedness, and `(𝒥_n^(0))^α = P_n^(θ α) Q_n^(α)`.
* `blockToFlatAlgEquiv`,
  `IsFiniteHungryTodaII.charpoly_blockToFlat_finiteTodaJ`: flattening `AlgEquiv` from
  `n × n` matrices of `p × p` blocks to `(n * p) × (n * p)` scalar matrices, and invariance of
  the characteristic polynomial across all Toda steps `α`.
* `generalizedBlockQdSweep`, `generalizedBlockQdIter`,
  `eq_generalizedBlockQdSweep_iff`: the inner sweep and `N`-iteration outer loop of the
  generalized block qd-algorithm, together with exact soundness and uniqueness under unit pivots.
* `example1J0Flat`, `example1PaperDisplayed`,
  `example1J0Flat_apply_eight_one`, `example1J0Flat_eq_except_eight_one`,
  `example2J0Flat`, `example2PaperDisplayed`,
  `example2J0Flat_eq_paperDisplayed`: exact integer-matrix verification of the two
  numerical examples.

## Source correspondence

* Section 4.1, eq. `\eqref{toda2}`: `IsFiniteHungryTodaII`.
* Section 4.1, eqs. `\eqref{pt}`–`\eqref{dpt}` and Section 4.2, eq. `\eqref{lnrn}`:
  `blockSuperShift`, `blockSubShift`, `finiteTodaR`, `finiteTodaL`,
  `finiteTodaLInv`, `finiteTodaLProd`, `finiteTodaJ`,
  `finiteTodaJ_apply_eq_zero_of_gt_succ`, `finiteTodaJ_apply_superdiag`,
  `finiteTodaJ_apply_eq_zero_of_gt_add_theta`.
* Section 4.1, Theorem 4.1 (`\eqref{sub1}`–`\eqref{sub3}`) and eq. `\eqref{glr}`:
  `finiteTodaR_mul_finiteTodaL_iff`, `IsFiniteHungryTodaII.finiteTodaJ_succ`,
  `IsFiniteHungryTodaII.finiteTodaJ_add_theta`,
  `IsFiniteHungryTodaII.charpoly_blockToFlat_finiteTodaJ`.
* Section 4.2, proof of Theorem 4.2 (`\label{th.1}`, similarity and power factorizations):
  `finiteTodaP`, `finiteTodaQ`,
  `IsFiniteHungryTodaII.finiteTodaJ_eq_conj_finiteTodaP`,
  `IsFiniteHungryTodaII.finiteTodaJ_zero_pow`.
* Section 4.2, Algorithm 1 (`\label{algorithm1}`): `generalizedBlockQdSweep`,
  `generalizedBlockQdIter`, `eq_generalizedBlockQdSweep_iff`,
  `isFiniteHungryTodaII_of_generalizedBlockQdSweep`.
* Section 5, Example 5.1 (`\label{eg1}`, eq. `\eqref{15}`) and Example 5.2 (`\label{eg2}`,
  eq. `\eqref{8}`): `example1Q0`, `example1E`, `example1J0Flat`,
  `example1PaperDisplayed`, `example1J0Flat_apply_eight_one`,
  `example1J0Flat_eq_except_eight_one`, `example2Q0`, `example2E`,
  `example2J0Flat`, `example2PaperDisplayed`,
  `example2J0Flat_eq_paperDisplayed`.

## Formalization notes

* In Example 5.1, eqs. (5.1)–(5.2) of `arXiv:2404.13492v1`, the displayed `15 × 15`
  matrix prints `31` in `1`-indexed position `(9, 2)` (`0`-indexed `(8, 1)`), whereas the exact
  product `ℒ_5^(0) ℒ_5^(1) ℛ_5^(0)` of the stated `3 × 3` input blocks evaluates to `131` at
  that entry and agrees with the displayed matrix at all remaining `224` entries
  (`example1J0Flat_apply_eight_one`, `example1J0Flat_eq_except_eight_one`).
-/

@[expose] public section

namespace Papers.arxiv_2404_13492

open Matrix

/-! ### Block shift matrices -/

section Shift

/-- The `n × n` superdiagonal shift matrix with `1` at entries `(i, j)` satisfying
`j.val = i.val + 1` and `0` elsewhere. -/
def blockSuperShift (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0

/-- Definitional unfolding of `blockSuperShift`. -/
theorem blockSuperShift_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    blockSuperShift n R = Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `blockSuperShift`. -/
@[simp, grind =]
theorem blockSuperShift_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    blockSuperShift n R i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- The `n × n` subdiagonal shift matrix with `1` at entries `(i, j)` satisfying
`i.val = j.val + 1` and `0` elsewhere. -/
def blockSubShift (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- Definitional unfolding of `blockSubShift`. -/
theorem blockSubShift_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    blockSubShift n R = Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `blockSubShift`. -/
@[simp, grind =]
theorem blockSubShift_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    blockSubShift n R i j = if i.val = j.val + 1 then 1 else 0 := rfl

/-- The transpose of the superdiagonal shift matrix is the subdiagonal shift matrix. -/
@[simp, grind =]
theorem transpose_blockSuperShift (n : ℕ) (R : Type*) [Zero R] [One R] :
    (blockSuperShift n R)ᵀ = blockSubShift n R := by ext; rfl

/-- The transpose of the subdiagonal shift matrix is the superdiagonal shift matrix. -/
@[simp, grind =]
theorem transpose_blockSubShift (n : ℕ) (R : Type*) [Zero R] [One R] :
    (blockSubShift n R)ᵀ = blockSuperShift n R := by ext; rfl

end Shift

/-! ### Finite non-commutative hungry Toda-II system and truncated spectral operators -/

section Ring

variable {R : Type*} [Ring R]

/-- The finite-dimensional non-commutative discrete hungry Toda-II system with step parameter
`θ` and truncation size `n` over an associative ring `R`, subject to zero boundary conditions
`e α 0 = 0` and `e α (Fin.last n) = 0`. -/
def IsFiniteHungryTodaII (θ n : ℕ) (q : ℕ → Fin n → R) (e : ℕ → Fin (n + 1) → R) : Prop :=
  (∀ α, e α 0 = 0 ∧ e α (Fin.last n) = 0) ∧
    (∀ α (i : Fin n), q (α + 1) i + e (α + θ) i.castSucc = q α i + e α i.succ) ∧
    (∀ α (i : Fin n) (h : i.val + 1 < n),
      e (α + θ) ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ * q (α + 1) i =
        q α ⟨i.val + 1, h⟩ * e α ⟨i.val + 1, Nat.lt_succ_of_lt h⟩)

/-- Definitional characterization of `IsFiniteHungryTodaII`. -/
theorem isFiniteHungryTodaII_def (θ n : ℕ) (q : ℕ → Fin n → R) (e : ℕ → Fin (n + 1) → R) :
    IsFiniteHungryTodaII θ n q e ↔
      (∀ α, e α 0 = 0 ∧ e α (Fin.last n) = 0) ∧
        (∀ α (i : Fin n), q (α + 1) i + e (α + θ) i.castSucc = q α i + e α i.succ) ∧
        (∀ α (i : Fin n) (h : i.val + 1 < n),
          e (α + θ) ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ * q (α + 1) i =
            q α ⟨i.val + 1, h⟩ * e α ⟨i.val + 1, Nat.lt_succ_of_lt h⟩) := Iff.rfl

/-- Left zero boundary condition `e α 0 = 0` of a finite hungry Toda-II trajectory. -/
theorem IsFiniteHungryTodaII.e_zero {θ n : ℕ} {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) : e α 0 = 0 := (h.1 α).1

/-- Right zero boundary condition `e α (Fin.last n) = 0` of a finite hungry Toda-II trajectory. -/
theorem IsFiniteHungryTodaII.e_last {θ n : ℕ} {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) : e α (Fin.last n) = 0 := (h.1 α).2

/-- Additive evolution law `q (α + 1) i + e (α + θ) i.castSucc = q α i + e α i.succ` of a finite
hungry Toda-II trajectory. -/
theorem IsFiniteHungryTodaII.q_succ_add_e_shift {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) (i : Fin n) :
    q (α + 1) i + e (α + θ) i.castSucc = q α i + e α i.succ := h.2.1 α i

/-- Multiplicative evolution law of a finite hungry Toda-II trajectory on interior indices
`i.val + 1 < n`. -/
theorem IsFiniteHungryTodaII.e_shift_mul_q_succ {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) (i : Fin n)
    (hi : i.val + 1 < n) :
    e (α + θ) ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ * q (α + 1) i =
      q α ⟨i.val + 1, hi⟩ * e α ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ := h.2.2 α i hi

/-- The truncated upper-bidiagonal spectral matrix `ℛ_n = Λ + diag(q)` with `q` on the main
diagonal and `1` on the superdiagonal. -/
def finiteTodaR {n : ℕ} (q : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  blockSuperShift n R + Matrix.diagonal q

/-- Definitional unfolding of `finiteTodaR`. -/
theorem finiteTodaR_def {n : ℕ} (q : Fin n → R) :
    finiteTodaR q = blockSuperShift n R + Matrix.diagonal q := rfl

/-- Entrywise evaluation of `finiteTodaR q`. -/
@[simp, grind =]
theorem finiteTodaR_apply {n : ℕ} (q : Fin n → R) (i j : Fin n) :
    finiteTodaR q i j = if i = j then q i else if j.val = i.val + 1 then 1 else 0 := by
  rw [finiteTodaR_def, Matrix.add_apply, blockSuperShift_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, diagonal_apply_ne _ hij, add_zero]

/-- Diagonal entries of `finiteTodaR q` equal `q i`. -/
theorem finiteTodaR_apply_self {n : ℕ} (q : Fin n → R) (i : Fin n) :
    finiteTodaR q i i = q i := by simp

/-- Superdiagonal entries `(i, j)` (`j.val = i.val + 1`) of `finiteTodaR q` equal `1`. -/
theorem finiteTodaR_apply_superdiag {n : ℕ} (q : Fin n → R) {i j : Fin n}
    (h : j.val = i.val + 1) : finiteTodaR q i j = 1 := by
  have hne : i ≠ j := fun hij ↦ by rw [hij] at h; omega
  rw [finiteTodaR_apply, ite_eq_right hne, ite_eq_left h]

/-- Entries of `finiteTodaR q` off the diagonal and superdiagonal vanish. -/
theorem finiteTodaR_apply_eq_zero {n : ℕ} (q : Fin n → R) {i j : Fin n}
    (hne : i ≠ j) (hsup : j.val ≠ i.val + 1) : finiteTodaR q i j = 0 := by
  rw [finiteTodaR_apply, ite_eq_right hne, ite_eq_right hsup]

/-- The truncated unit lower-bidiagonal spectral matrix `ℒ_n = I + diag(e_0, …, e_{n-1}) Λᵀ`,
whose `(i, i)` entry is `1` and whose `(i, j)` subdiagonal entry (`i.val = j.val + 1`) is
`e_{j + 1}`. -/
def finiteTodaL {n : ℕ} (e : Fin (n + 1) → R) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R

/-- Definitional unfolding of `finiteTodaL`. -/
theorem finiteTodaL_def {n : ℕ} (e : Fin (n + 1) → R) :
    finiteTodaL e = 1 + Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R := rfl

/-- Entrywise evaluation of `finiteTodaL e`. -/
@[simp, grind =]
theorem finiteTodaL_apply {n : ℕ} (e : Fin (n + 1) → R) (i j : Fin n) :
    finiteTodaL e i j = if i = j then 1 else if i.val = j.val + 1 then e j.succ else 0 := by
  rw [finiteTodaL_def, Matrix.add_apply, diagonal_mul, blockSubShift_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hne : ¬i.val = i.val + 1 := by omega
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, mul_zero, add_zero]
  · rw [ite_eq_right hij, ite_eq_right hij, zero_add]
    by_cases hsub : i.val = j.val + 1
    · rw [ite_eq_left hsub, ite_eq_left hsub, mul_one]
      congr 1; ext; simpa using hsub
    · rw [ite_eq_right hsub, ite_eq_right hsub, mul_zero]

/-- Diagonal entries of `finiteTodaL e` equal `1`. -/
theorem finiteTodaL_apply_self {n : ℕ} (e : Fin (n + 1) → R) (i : Fin n) :
    finiteTodaL e i i = 1 := by simp

/-- Subdiagonal entries `(i, j)` (`i.val = j.val + 1`) of `finiteTodaL e` equal
`e ⟨j.val + 1, _⟩`. -/
theorem finiteTodaL_apply_subdiag {n : ℕ} (e : Fin (n + 1) → R) {i j : Fin n}
    (h : i.val = j.val + 1) :
    finiteTodaL e i j = e ⟨j.val + 1, Nat.lt_succ_of_lt (h ▸ i.isLt)⟩ := by
  have hne : i ≠ j := fun hij ↦ by rw [hij] at h; omega
  rw [finiteTodaL_apply, ite_eq_right hne, ite_eq_left h]; rfl

/-- Entries of `finiteTodaL e` off the diagonal and subdiagonal vanish. -/
theorem finiteTodaL_apply_eq_zero {n : ℕ} (e : Fin (n + 1) → R) {i j : Fin n}
    (hne : i ≠ j) (hsub : i.val ≠ j.val + 1) : finiteTodaL e i j = 0 := by
  rw [finiteTodaL_apply, ite_eq_right hne, ite_eq_right hsub]

/-! ### Unconditional invertibility of `finiteTodaL` via truncated Neumann series -/

/-- The explicit inverse of `finiteTodaL e` over any associative ring `R`, constructed as the
truncated geometric series `∑_{k < n} (-N)^k` of the strictly lower-bidiagonal nilpotent matrix
`N = diag(e_0, …, e_{n-1}) Λᵀ`. -/
def finiteTodaLInv {n : ℕ} (e : Fin (n + 1) → R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n,
    (-(Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R)) ^ k

/-- Definitional unfolding of `finiteTodaLInv`. -/
theorem finiteTodaLInv_def {n : ℕ} (e : Fin (n + 1) → R) :
    finiteTodaLInv e =
      ∑ k ∈ Finset.range n,
        (-(Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R)) ^ k := rfl

private lemma pow_apply_eq_zero_of_strictLower {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j : Fin n, i.val ≤ j.val → M i j = 0) :
    ∀ (r : ℕ) (i j : Fin n), i.val < j.val + r → (M ^ r) i j = 0
  | 0, i, j, hij => by
      have hne : i ≠ j := fun h ↦ by rw [h] at hij; omega
      simp [hne]
  | r + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k.val ≤ j.val
      · rw [hM k j hkj, mul_zero]
      · rw [pow_apply_eq_zero_of_strictLower hM r i k (by omega), zero_mul]

private lemma neg_subdiagPart_pow_self {n : ℕ} (e : Fin (n + 1) → R) :
    (-(Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R)) ^ n = 0 := by
  have hStrict :
      ∀ i j : Fin n, i.val ≤ j.val →
        (-(Matrix.diagonal (fun k : Fin n ↦ e k.castSucc) * blockSubShift n R)) i j = 0 := by
    intro i j hij
    have hne : ¬i.val = j.val + 1 := by omega
    rw [Matrix.neg_apply, diagonal_mul, blockSubShift_apply, ite_eq_right hne, mul_zero, neg_zero]
  ext i j
  exact pow_apply_eq_zero_of_strictLower hStrict n i j (by omega)

private lemma one_sub_mul_geom_sum {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range m, x ^ k) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ', sub_add_sub_cancel]

private lemma geom_sum_mul_one_sub {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (∑ k ∈ Finset.range m, x ^ k) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ, sub_add_sub_cancel]

/-- Right inverse identity `finiteTodaL e * finiteTodaLInv e = 1` over any ring `R`. -/
@[simp, grind =]
theorem finiteTodaL_mul_finiteTodaLInv {n : ℕ} (e : Fin (n + 1) → R) :
    finiteTodaL e * finiteTodaLInv e = 1 := by
  set N : Matrix (Fin n) (Fin n) R :=
    Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R
  have h1 : finiteTodaL e = 1 - (-N) := by rw [finiteTodaL_def, sub_neg_eq_add]
  rw [h1, finiteTodaLInv_def, one_sub_mul_geom_sum (-N) n, neg_subdiagPart_pow_self, sub_zero]

/-- Left inverse identity `finiteTodaLInv e * finiteTodaL e = 1` over any ring `R`. -/
@[simp, grind =]
theorem finiteTodaLInv_mul_finiteTodaL {n : ℕ} (e : Fin (n + 1) → R) :
    finiteTodaLInv e * finiteTodaL e = 1 := by
  set N : Matrix (Fin n) (Fin n) R :=
    Matrix.diagonal (fun i : Fin n ↦ e i.castSucc) * blockSubShift n R
  have h1 : finiteTodaL e = 1 - (-N) := by rw [finiteTodaL_def, sub_neg_eq_add]
  rw [h1, finiteTodaLInv_def, geom_sum_mul_one_sub (-N) n, neg_subdiagPart_pow_self, sub_zero]

/-- The unit lower-bidiagonal spectral matrix `finiteTodaL e` is a unit over any ring `R`. -/
@[simp]
theorem isUnit_finiteTodaL {n : ℕ} (e : Fin (n + 1) → R) : IsUnit (finiteTodaL e) :=
  ⟨⟨finiteTodaL e, finiteTodaLInv e, finiteTodaL_mul_finiteTodaLInv e,
    finiteTodaLInv_mul_finiteTodaL e⟩, rfl⟩

/-- `Ring.inverse` of `finiteTodaL e` agrees with `finiteTodaLInv e` over any ring `R`. -/
@[simp, grind =]
theorem ringInverse_finiteTodaL {n : ℕ} (e : Fin (n + 1) → R) :
    Ring.inverse (finiteTodaL e) = finiteTodaLInv e :=
  Ring.inverse_unit
    ⟨finiteTodaL e, finiteTodaLInv e, finiteTodaL_mul_finiteTodaLInv e,
      finiteTodaLInv_mul_finiteTodaL e⟩

/-! ### Multi-step products `finiteTodaLProd` and spectral operator `finiteTodaJ` -/

/-- The `θ`-factor product `ℒ_n^(α) ℒ_n^(α + 1) ⋯ ℒ_n^(α + θ - 1)` of unit lower-bidiagonal
spectral matrices starting at index `α`. -/
def finiteTodaLProd {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  ((List.range θ).map (fun r ↦ finiteTodaL (e (α + r)))).prod

/-- Definitional unfolding of `finiteTodaLProd`. -/
theorem finiteTodaLProd_def {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaLProd θ e α = ((List.range θ).map (fun r ↦ finiteTodaL (e (α + r)))).prod := rfl

/-- Empty (`θ = 0`) product `finiteTodaLProd 0 e α` equals `1`. -/
@[simp, grind =]
theorem finiteTodaLProd_zero {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaLProd 0 e α = 1 := rfl

/-- Appending one factor on the right of `finiteTodaLProd`. -/
theorem finiteTodaLProd_succ {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaLProd (θ + 1) e α = finiteTodaLProd θ e α * finiteTodaL (e (α + θ)) := by
  simp [finiteTodaLProd_def, List.range_succ]

/-- Splitting off the leading factor on the left of `finiteTodaLProd`. -/
theorem finiteTodaLProd_succ' {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaLProd (θ + 1) e α = finiteTodaL (e α) * finiteTodaLProd θ e (α + 1) := by
  induction θ with
  | zero => simp [finiteTodaLProd_def]
  | succ θ ih =>
      rw [finiteTodaLProd_succ (θ + 1), ih, finiteTodaLProd_succ, mul_assoc,
        show α + 1 + θ = α + (θ + 1) by omega]

/-- Addition law for consecutive products `finiteTodaLProd`. -/
theorem finiteTodaLProd_add {n : ℕ} (θ₁ θ₂ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaLProd (θ₁ + θ₂) e α =
      finiteTodaLProd θ₁ e α * finiteTodaLProd θ₂ e (α + θ₁) := by
  induction θ₂ with
  | zero => simp
  | succ θ₂ ih =>
      rw [← Nat.add_assoc, finiteTodaLProd_succ, ih, finiteTodaLProd_succ, mul_assoc,
        show α + θ₁ + θ₂ = α + (θ₁ + θ₂) by omega]

/-- Every `θ`-factor product `finiteTodaLProd θ e α` is invertible over any ring `R`. -/
@[simp]
theorem isUnit_finiteTodaLProd {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    IsUnit (finiteTodaLProd θ e α) := by
  induction θ with
  | zero => simp
  | succ θ ih => exact finiteTodaLProd_succ θ e α ▸ ih.mul (isUnit_finiteTodaL _)

/-- The truncated spectral matrix `𝒥_n^(α) = ℒ_n^(α) ⋯ ℒ_n^(α + θ - 1) ℛ_n^(α)`. -/
def finiteTodaJ {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  finiteTodaLProd θ e α * finiteTodaR (q α)

/-- Definitional unfolding of `finiteTodaJ`. -/
theorem finiteTodaJ_def {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaJ θ q e α = finiteTodaLProd θ e α * finiteTodaR (q α) := rfl

/-! ### Lax compatibility, similarity evolution, generalized block LR, and bandedness -/

private lemma blockSuperShift_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (blockSuperShift n R * A) i j = if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro k _ hk
      rw [blockSuperShift_apply, ite_eq_right (fun hv ↦ hk (Fin.ext hv)), zero_mul]
    · simp
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [blockSuperShift_apply, ite_eq_right (by omega), zero_mul]

private lemma blockSubShift_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (blockSubShift n R * A) i j = if h : 0 < i.val then A ⟨i.val - 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < i.val
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have hv : i.val = (⟨i.val - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      rw [blockSubShift_apply, ite_eq_left hv, one_mul]
    · intro k _ hk
      have hne : i.val ≠ k.val + 1 := fun hv ↦ hk (Fin.ext (by dsimp; omega))
      rw [blockSubShift_apply, ite_eq_right hne, zero_mul]
    · simp
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [blockSubShift_apply, ite_eq_right (by omega), zero_mul]

/-- Single-step matrix compatibility `ℛ_n(q) ℒ_n(e) = ℒ_n(e') ℛ_n(q')` under zero boundary
conditions is equivalent to the single-step finite hungry Toda-II equations. -/
theorem finiteTodaR_mul_finiteTodaL_eq_iff {n : ℕ} {q q' : Fin n → R} {e e' : Fin (n + 1) → R}
    (heLast : e (Fin.last n) = 0) (he'0 : e' 0 = 0) :
    finiteTodaR q * finiteTodaL e = finiteTodaL e' * finiteTodaR q' ↔
      (∀ i : Fin n, q' i + e' i.castSucc = q i + e i.succ) ∧
        (∀ (i : Fin n) (h : i.val + 1 < n),
          e' ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ * q' i =
            q ⟨i.val + 1, h⟩ * e ⟨i.val + 1, Nat.lt_succ_of_lt h⟩) := by
  have hLHS : ∀ i j : Fin n, (finiteTodaR q * finiteTodaL e) i j =
      (if h : i.val + 1 < n then finiteTodaL e ⟨i.val + 1, h⟩ j else 0) +
        q i * finiteTodaL e i j := fun i j ↦ by
    rw [finiteTodaR_def, add_mul, Matrix.add_apply, blockSuperShift_mul_apply, diagonal_mul]
  have hRHS : ∀ i j : Fin n, (finiteTodaL e' * finiteTodaR q') i j =
      finiteTodaR q' i j + e' i.castSucc *
        (if h : 0 < i.val then finiteTodaR q' ⟨i.val - 1, by omega⟩ j else 0) := fun i j ↦ by
    rw [finiteTodaL_def, add_mul, one_mul, mul_assoc, Matrix.add_apply, diagonal_mul,
      blockSubShift_mul_apply]
  have hDiagL : ∀ i : Fin n, (finiteTodaR q * finiteTodaL e) i i = q i + e i.succ := fun i ↦ by
    rw [hLHS, finiteTodaL_apply_self, mul_one, add_comm]
    by_cases h : i.val + 1 < n
    · rw [dite_eq_left h, finiteTodaL_apply_subdiag e (i := ⟨i.val + 1, h⟩) (j := i) rfl]; rfl
    · rw [dite_eq_right h, show i.succ = Fin.last n from Fin.ext (by dsimp [Fin.last]; omega),
        heLast]
  have hDiagR : ∀ i : Fin n, (finiteTodaL e' * finiteTodaR q') i i = q' i + e' i.castSucc :=
    fun i ↦ by
      rw [hRHS, finiteTodaR_apply_self]
      by_cases h : 0 < i.val
      · rw [dite_eq_left h,
          finiteTodaR_apply_superdiag q' (i := ⟨i.val - 1, by omega⟩) (j := i) (by dsimp; omega),
          mul_one]
      · rw [dite_eq_right h, mul_zero, show i.castSucc = 0 from Fin.ext (by dsimp; omega), he'0]
  constructor
  · intro hmat
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have hd := congrFun (congrFun hmat i) i
      rw [hDiagL, hDiagR] at hd; exact hd.symm
    · let i₁ : Fin n := ⟨i.val + 1, hi⟩
      have hent := congrFun (congrFun hmat i₁) i
      rw [hLHS, hRHS] at hent
      have hne : i₁ ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
      have hfirst : (if h : i₁.val + 1 < n then finiteTodaL e ⟨i₁.val + 1, h⟩ i else 0) = 0 := by
        split_ifs with h2
        · exact finiteTodaL_apply_eq_zero e (fun h ↦ by
            have := congrArg Fin.val h; dsimp [i₁] at this; omega) (by dsimp [i₁]; omega)
        · rfl
      have hpos : 0 < i₁.val := by dsimp [i₁]; omega
      have hprev : (⟨i₁.val - 1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hfirst, zero_add, finiteTodaL_apply_subdiag e (i := i₁) (j := i) rfl,
        finiteTodaR_apply_eq_zero q' hne (by dsimp [i₁]; omega), zero_add, dite_eq_left hpos,
        hprev, finiteTodaR_apply_self] at hent
      exact hent.symm
  · rintro ⟨hadd, hmul⟩
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hDiagL, hDiagR, hadd i]
    · rw [hLHS, hRHS]
      by_cases hsup : j.val = i.val + 1
      · have hlt : i.val + 1 < n := hsup ▸ j.isLt
        have hr2 : (if h : 0 < i.val then finiteTodaR q' ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
          split_ifs with hp
          · exact finiteTodaR_apply_eq_zero q' (fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
          · rfl
        rw [dite_eq_left hlt, show (⟨i.val + 1, hlt⟩ : Fin n) = j from Fin.ext hsup.symm,
          finiteTodaL_apply_self, finiteTodaL_apply_eq_zero e hij (by omega), mul_zero, add_zero,
          finiteTodaR_apply_superdiag q' hsup, hr2, mul_zero, add_zero]
      · by_cases hsub : i.val = j.val + 1
        · have hjlt : j.val + 1 < n := hsub ▸ i.isLt
          have hi_eq : i = ⟨j.val + 1, hjlt⟩ := Fin.ext hsub
          subst hi_eq
          have hfirst : (if h : j.val + 1 + 1 < n then
              finiteTodaL e ⟨j.val + 1 + 1, h⟩ j else 0) = 0 := by
            split_ifs with h2
            · exact finiteTodaL_apply_eq_zero e (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega) (by dsimp; omega)
            · rfl
          have hpos : 0 < (⟨j.val + 1, hjlt⟩ : Fin n).val := by dsimp; omega
          have hprev : (⟨(⟨j.val + 1, hjlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j :=
            Fin.ext rfl
          rw [hfirst, zero_add, finiteTodaL_apply_subdiag e (i := ⟨j.val + 1, hjlt⟩) (j := j) rfl,
            finiteTodaR_apply_eq_zero q' hij hsup, zero_add, dite_eq_left hpos, hprev,
            finiteTodaR_apply_self]
          exact (hmul j hjlt).symm
        · have hl1 : (if h : i.val + 1 < n then finiteTodaL e ⟨i.val + 1, h⟩ j else 0) = 0 := by
            split_ifs with h2
            · exact finiteTodaL_apply_eq_zero e
                (fun h ↦ hsup (congrArg Fin.val h).symm) (by dsimp; omega)
            · rfl
          have hr2 :
              (if h : 0 < i.val then finiteTodaR q' ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
            split_ifs with hp
            · exact finiteTodaR_apply_eq_zero q' (fun h ↦ hsub (by
                have := congrArg Fin.val h; dsimp at this; omega)) (by dsimp; omega)
            · rfl
          rw [hl1, finiteTodaL_apply_eq_zero e hij hsub, mul_zero, add_zero,
            finiteTodaR_apply_eq_zero q' hij hsup, hr2, mul_zero, add_zero]

/-- Assuming the zero boundary conditions `e α 0 = 0` and `e α (Fin.last n) = 0`, the Lax
compatibility `ℛ_n^(α) ℒ_n^(α) = ℒ_n^(α + θ) ℛ_n^(α + 1)` for all `α` is equivalent to the
finite non-commutative hungry Toda-II system. -/
theorem finiteTodaR_mul_finiteTodaL_iff {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (hb : ∀ α, e α 0 = 0 ∧ e α (Fin.last n) = 0) :
    (∀ α, finiteTodaR (q α) * finiteTodaL (e α) =
      finiteTodaL (e (α + θ)) * finiteTodaR (q (α + 1))) ↔
      IsFiniteHungryTodaII θ n q e := by
  rw [isFiniteHungryTodaII_def]
  refine ⟨fun hLax ↦ ⟨hb, fun α i ↦ ?_, fun α i hi ↦ ?_⟩, fun ⟨_, hadd, hmul⟩ α ↦ ?_⟩
  · exact ((finiteTodaR_mul_finiteTodaL_eq_iff (hb α).2 (hb (α + θ)).1).mp (hLax α)).1 i
  · exact ((finiteTodaR_mul_finiteTodaL_eq_iff (hb α).2 (hb (α + θ)).1).mp (hLax α)).2 i hi
  · exact (finiteTodaR_mul_finiteTodaL_eq_iff (hb α).2 (hb (α + θ)).1).mpr ⟨hadd α, hmul α⟩

/-- Lax compatibility `ℛ_n^(α) ℒ_n^(α) = ℒ_n^(α + θ) ℛ_n^(α + 1)` extracted from a solution of
`IsFiniteHungryTodaII`. -/
theorem IsFiniteHungryTodaII.finiteTodaR_mul_finiteTodaL {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaR (q α) * finiteTodaL (e α) =
      finiteTodaL (e (α + θ)) * finiteTodaR (q (α + 1)) :=
  (finiteTodaR_mul_finiteTodaL_iff h.1).mpr h α

private lemma IsFiniteHungryTodaII.finiteTodaL_mul_finiteTodaJ_succ {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaL (e α) * finiteTodaJ θ q e (α + 1) =
      finiteTodaJ θ q e α * finiteTodaL (e α) := by
  have hshift : finiteTodaL (e α) * finiteTodaLProd θ e (α + 1) =
      finiteTodaLProd θ e α * finiteTodaL (e (α + θ)) := by
    rw [← finiteTodaLProd_succ', finiteTodaLProd_succ]
  calc
    finiteTodaL (e α) * finiteTodaJ θ q e (α + 1)
        = (finiteTodaL (e α) * finiteTodaLProd θ e (α + 1)) * finiteTodaR (q (α + 1)) := by
            rw [finiteTodaJ_def, mul_assoc]
    _ = finiteTodaLProd θ e α * (finiteTodaL (e (α + θ)) * finiteTodaR (q (α + 1))) := by
            rw [hshift, mul_assoc]
    _ = finiteTodaJ θ q e α * finiteTodaL (e α) := by
            rw [← h.finiteTodaR_mul_finiteTodaL α, ← mul_assoc, finiteTodaJ_def]

/-- Single-step similarity evolution `𝒥_n^(α + 1) = (ℒ_n^(α))⁻¹ 𝒥_n^(α) ℒ_n^(α)` expressed via
`Ring.inverse`. -/
theorem IsFiniteHungryTodaII.finiteTodaJ_succ {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaJ θ q e (α + 1) =
      Ring.inverse (finiteTodaL (e α)) * finiteTodaJ θ q e α * finiteTodaL (e α) := by
  rw [ringInverse_finiteTodaL, mul_assoc, ← h.finiteTodaL_mul_finiteTodaJ_succ α,
    ← mul_assoc, finiteTodaLInv_mul_finiteTodaL, one_mul]

/-- Single-step similarity evolution `𝒥_n^(α + 1) = (ℒ_n^(α))⁻¹ 𝒥_n^(α) ℒ_n^(α)` expressed via
the explicit polynomial inverse `finiteTodaLInv`. -/
theorem IsFiniteHungryTodaII.finiteTodaJ_succ_eq_mul_finiteTodaLInv {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaJ θ q e (α + 1) =
      finiteTodaLInv (e α) * finiteTodaJ θ q e α * finiteTodaL (e α) := by
  rw [← ringInverse_finiteTodaL]; exact h.finiteTodaJ_succ α

private lemma IsFiniteHungryTodaII.finiteTodaR_mul_finiteTodaLProd {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α k : ℕ) :
    finiteTodaR (q α) * finiteTodaLProd k e α =
      finiteTodaLProd k e (α + θ) * finiteTodaR (q (α + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        finiteTodaR (q α) * finiteTodaLProd (k + 1) e α
            = finiteTodaLProd k e (α + θ) *
                (finiteTodaR (q (α + k)) * finiteTodaL (e (α + k))) := by
                rw [finiteTodaLProd_succ, ← mul_assoc, ih, mul_assoc]
        _ = finiteTodaLProd (k + 1) e (α + θ) * finiteTodaR (q (α + (k + 1))) := by
                rw [h.finiteTodaR_mul_finiteTodaL (α + k),
                  show α + k + θ = α + θ + k by omega, show α + k + 1 = α + (k + 1) by omega,
                  ← mul_assoc, ← finiteTodaLProd_succ]

/-- Generalized block `LR` flip identity: advancing `𝒥_n^(α)` by `θ` steps reverses the order of
`finiteTodaLProd θ e α` and `finiteTodaR (q α)`. -/
theorem IsFiniteHungryTodaII.finiteTodaJ_add_theta {θ n : ℕ} {q : ℕ → Fin n → R}
    {e : ℕ → Fin (n + 1) → R} (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaJ θ q e (α + θ) = finiteTodaR (q α) * finiteTodaLProd θ e α := by
  rw [h.finiteTodaR_mul_finiteTodaLProd α θ, finiteTodaJ_def]

/-! ### Banded block lower Hessenberg structure of `finiteTodaJ` -/

private lemma finiteTodaLProd_apply_eq_zero_of_gt {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R)
    (α : ℕ) {i j : Fin n} (hij : j.val > i.val) : finiteTodaLProd θ e α i j = 0 := by
  induction θ generalizing i j with
  | zero => simp [show i ≠ j from fun h ↦ by rw [h] at hij; omega]
  | succ θ ih =>
      rw [finiteTodaLProd_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k.val > i.val
      · rw [ih hki, zero_mul]
      · rw [finiteTodaL_apply_eq_zero _ (fun h ↦ by rw [h] at hki; omega) (by omega), mul_zero]

private lemma finiteTodaLProd_apply_self {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R)
    (α : ℕ) (i : Fin n) : finiteTodaLProd θ e α i i = 1 := by
  induction θ with
  | zero => simp
  | succ θ ih =>
      rw [finiteTodaLProd_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih, finiteTodaL_apply_self, mul_one]
      · intro k _ hki
        by_cases hgt : k.val > i.val
        · rw [finiteTodaLProd_apply_eq_zero_of_gt θ e α hgt, zero_mul]
        · rw [finiteTodaL_apply_eq_zero _ hki (by omega), mul_zero]
      · simp

private lemma finiteTodaLProd_apply_eq_zero_of_gt_add_theta {n : ℕ} (θ : ℕ)
    (e : ℕ → Fin (n + 1) → R) (α : ℕ) {i j : Fin n} (hij : i.val > j.val + θ) :
    finiteTodaLProd θ e α i j = 0 := by
  induction θ generalizing i j with
  | zero => simp [show i ≠ j from fun h ↦ by rw [h] at hij; omega]
  | succ θ ih =>
      rw [finiteTodaLProd_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k.val > j.val + 1
      · rw [finiteTodaL_apply_eq_zero _ (fun h ↦ by rw [h] at hkj; omega) (by omega), mul_zero]
      · rw [ih (by omega), zero_mul]

/-- The spectral matrix `finiteTodaJ θ q e α` is lower Hessenberg: all entries strictly above the
first superdiagonal (`j.val > i.val + 1`) vanish. -/
theorem finiteTodaJ_apply_eq_zero_of_gt_succ {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R)
    (e : ℕ → Fin (n + 1) → R) (α : ℕ) {i j : Fin n} (h : j.val > i.val + 1) :
    finiteTodaJ θ q e α i j = 0 := by
  rw [finiteTodaJ_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k.val > i.val
  · rw [finiteTodaLProd_apply_eq_zero_of_gt θ e α hki, zero_mul]
  · rw [finiteTodaR_apply_eq_zero _ (fun hkj ↦ by rw [hkj] at hki; omega) (by omega), mul_zero]

/-- The first superdiagonal (`j.val = i.val + 1`) of `finiteTodaJ θ q e α` is identically `1`. -/
theorem finiteTodaJ_apply_superdiag {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R)
    (e : ℕ → Fin (n + 1) → R) (α : ℕ) {i j : Fin n} (h : j.val = i.val + 1) :
    finiteTodaJ θ q e α i j = 1 := by
  rw [finiteTodaJ_def, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [finiteTodaLProd_apply_self, finiteTodaR_apply_superdiag _ h, one_mul]
  · intro k _ hki
    by_cases hgt : k.val > i.val
    · rw [finiteTodaLProd_apply_eq_zero_of_gt θ e α hgt, zero_mul]
    · have hlt : k.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hgt) (Fin.val_ne_of_ne hki)
      rw [finiteTodaR_apply_eq_zero _ (fun hkj ↦ by rw [hkj] at hlt; omega) (by omega), mul_zero]
  · simp

/-- The spectral matrix `finiteTodaJ θ q e α` has lower bandwidth at most `θ`: all entries with
`i.val > j.val + θ` vanish. -/
theorem finiteTodaJ_apply_eq_zero_of_gt_add_theta {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R)
    (e : ℕ → Fin (n + 1) → R) (α : ℕ) {i j : Fin n} (h : i.val > j.val + θ) :
    finiteTodaJ θ q e α i j = 0 := by
  rw [finiteTodaJ_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k.val > j.val
  · rw [finiteTodaR_apply_eq_zero _ (fun h' ↦ by rw [h'] at hkj; omega) (by omega), mul_zero]
  · rw [finiteTodaLProd_apply_eq_zero_of_gt_add_theta θ e α (by omega), zero_mul]

/-! ### Cumulative factors `finiteTodaP` and `finiteTodaQ` and power factorization -/

/-- The cumulative lower-bidiagonal product `P_n^(α) = ℒ_n^(0) ℒ_n^(1) ⋯ ℒ_n^(α - 1)`. -/
def finiteTodaP {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) : Matrix (Fin n) (Fin n) R :=
  ((List.range α).map (fun k ↦ finiteTodaL (e k))).prod

/-- Definitional unfolding of `finiteTodaP`. -/
theorem finiteTodaP_def {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaP e α = ((List.range α).map (fun k ↦ finiteTodaL (e k))).prod := rfl

/-- Empty (`α = 0`) product `finiteTodaP e 0` equals `1`. -/
@[simp, grind =]
theorem finiteTodaP_zero {n : ℕ} (e : ℕ → Fin (n + 1) → R) : finiteTodaP e 0 = 1 := rfl

/-- Right-step recurrence `P_n^(α + 1) = P_n^(α) ℒ_n^(α)`. -/
theorem finiteTodaP_succ {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaP e (α + 1) = finiteTodaP e α * finiteTodaL (e α) := by
  simp [finiteTodaP_def, List.range_succ]

private lemma finiteTodaP_eq_finiteTodaLProd {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaP e α = finiteTodaLProd α e 0 := by simp [finiteTodaP_def, finiteTodaLProd_def]

/-- The cumulative factor `finiteTodaP e α` is invertible over any ring `R`. -/
@[simp]
theorem isUnit_finiteTodaP {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    IsUnit (finiteTodaP e α) :=
  finiteTodaP_eq_finiteTodaLProd e α ▸ isUnit_finiteTodaLProd α e 0

/-- Multiplicative splitting `P_n^(α + β) = P_n^(α) (ℒ_n^(α) ⋯ ℒ_n^(α + β - 1))`. -/
theorem finiteTodaP_add {n : ℕ} (e : ℕ → Fin (n + 1) → R) (α β : ℕ) :
    finiteTodaP e (α + β) = finiteTodaP e α * finiteTodaLProd β e α := by
  simpa [finiteTodaP_eq_finiteTodaLProd] using finiteTodaLProd_add α β e 0

/-- Multiplicative step for `θ`-multiples:
`P_n^(θ (α + 1)) = P_n^(θ α) (ℒ_n^(θ α) ⋯ ℒ_n^(θ α + θ - 1))`. -/
theorem finiteTodaP_mul_succ {n : ℕ} (θ : ℕ) (e : ℕ → Fin (n + 1) → R) (α : ℕ) :
    finiteTodaP e (θ * (α + 1)) = finiteTodaP e (θ * α) * finiteTodaLProd θ e (θ * α) := by
  rw [Nat.mul_succ, finiteTodaP_add]

/-- The descending upper-bidiagonal product `Q_n^(α) = ℛ_n^(θ (α - 1)) ⋯ ℛ_n^(θ) ℛ_n^(0)`. -/
def finiteTodaQ {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) (α : ℕ) : Matrix (Fin n) (Fin n) R :=
  ((List.range α).reverse.map (fun k ↦ finiteTodaR (q (θ * k)))).prod

/-- Definitional unfolding of `finiteTodaQ`. -/
theorem finiteTodaQ_def {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) (α : ℕ) :
    finiteTodaQ θ q α = ((List.range α).reverse.map (fun k ↦ finiteTodaR (q (θ * k)))).prod := rfl

/-- Empty (`α = 0`) product `finiteTodaQ θ q 0` equals `1`. -/
@[simp, grind =]
theorem finiteTodaQ_zero {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) : finiteTodaQ θ q 0 = 1 := rfl

/-- Left-step recurrence `Q_n^(α + 1) = ℛ_n^(θ α) Q_n^(α)`. -/
theorem finiteTodaQ_succ {n : ℕ} (θ : ℕ) (q : ℕ → Fin n → R) (α : ℕ) :
    finiteTodaQ θ q (α + 1) = finiteTodaR (q (θ * α)) * finiteTodaQ θ q α := by
  simp [finiteTodaQ_def, List.range_succ]

private lemma IsFiniteHungryTodaII.finiteTodaP_mul_finiteTodaJ {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaP e α * finiteTodaJ θ q e α = finiteTodaJ θ q e 0 * finiteTodaP e α := by
  induction α with
  | zero => simp
  | succ α ih =>
      rw [finiteTodaP_succ, mul_assoc, h.finiteTodaL_mul_finiteTodaJ_succ α, ← mul_assoc, ih,
        mul_assoc]

/-- Cumulative similarity identity `𝒥_n^(α) = (P_n^(α))⁻¹ 𝒥_n^(0) P_n^(α)` across `α` steps. -/
theorem IsFiniteHungryTodaII.finiteTodaJ_eq_conj_finiteTodaP {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    finiteTodaJ θ q e α =
      Ring.inverse (finiteTodaP e α) * finiteTodaJ θ q e 0 * finiteTodaP e α := by
  let u : (Matrix (Fin n) (Fin n) R)ˣ := (isUnit_finiteTodaP e α).unit
  have hu : (u : Matrix (Fin n) (Fin n) R) = finiteTodaP e α := IsUnit.unit_spec _
  rw [← hu, Ring.inverse_unit u, mul_assoc, hu, ← h.finiteTodaP_mul_finiteTodaJ α,
    ← hu, ← mul_assoc, Units.inv_mul, one_mul]

/-- Power factorization `(𝒥_n^(0))^α = P_n^(θ α) Q_n^(α)` relating powers of the initial spectral
matrix to the cumulative lower- and upper-bidiagonal products. -/
theorem IsFiniteHungryTodaII.finiteTodaJ_zero_pow {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    (finiteTodaJ θ q e 0) ^ α = finiteTodaP e (θ * α) * finiteTodaQ θ q α := by
  induction α with
  | zero => simp
  | succ α ih =>
      have hcomm := h.finiteTodaR_mul_finiteTodaLProd 0 (θ * α)
      simp only [Nat.zero_add] at hcomm
      have hprod := finiteTodaLProd_add θ (θ * α) e 0
      simp only [Nat.zero_add] at hprod
      calc
        (finiteTodaJ θ q e 0) ^ (α + 1)
            = finiteTodaLProd θ e 0 *
                (finiteTodaR (q 0) * finiteTodaLProd (θ * α) e 0) * finiteTodaQ θ q α := by
                rw [pow_succ', ih, finiteTodaJ_def, finiteTodaP_eq_finiteTodaLProd]
                simp only [mul_assoc]
        _ = (finiteTodaLProd θ e 0 * finiteTodaLProd (θ * α) e θ) *
              (finiteTodaR (q (θ * α)) * finiteTodaQ θ q α) := by
                rw [hcomm]; simp only [mul_assoc]
        _ = finiteTodaP e (θ * (α + 1)) * finiteTodaQ θ q (α + 1) := by
                rw [← hprod, ← finiteTodaP_eq_finiteTodaLProd, ← finiteTodaQ_succ,
                  show θ + θ * α = θ * (α + 1) by ring]

end Ring

/-! ### Flattening `AlgEquiv` and characteristic-polynomial invariance -/

section BlockToFlat

/-- Canonical `𝕜`-algebra equivalence flattening an `n × n` block matrix of `p × p` matrices into
an `(n * p) × (n * p)` scalar matrix via row-major block indexing `finProdFinEquiv`. -/
def blockToFlatAlgEquiv (n p : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] :
    Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜) ≃ₐ[𝕜]
      Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 :=
  (Matrix.compAlgEquiv (Fin n) (Fin p) 𝕜 𝕜).trans
    (Matrix.reindexAlgEquiv 𝕜 𝕜 finProdFinEquiv)

/-- Definitional unfolding of `blockToFlatAlgEquiv`. -/
theorem blockToFlatAlgEquiv_def (n p : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] :
    blockToFlatAlgEquiv n p 𝕜 =
      (Matrix.compAlgEquiv (Fin n) (Fin p) 𝕜 𝕜).trans
        (Matrix.reindexAlgEquiv 𝕜 𝕜 finProdFinEquiv) := rfl

/-- Entrywise evaluation of `blockToFlatAlgEquiv` at row-major block indices. -/
@[simp, grind =]
theorem blockToFlatAlgEquiv_apply (n p : ℕ) (𝕜 : Type*) [CommSemiring 𝕜]
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) (i j : Fin n) (a b : Fin p) :
    blockToFlatAlgEquiv n p 𝕜 M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = M i j a b := by
  simp [blockToFlatAlgEquiv_def]

/-- Entrywise evaluation of `(blockToFlatAlgEquiv n p 𝕜).symm`. -/
@[simp, grind =]
theorem blockToFlatAlgEquiv_symm_apply (n p : ℕ) (𝕜 : Type*) [CommSemiring 𝕜]
    (M : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) (i j : Fin n) (a b : Fin p) :
    (blockToFlatAlgEquiv n p 𝕜).symm M i j a b =
      M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by
  simp [blockToFlatAlgEquiv_def]

/-- Under the finite non-commutative hungry Toda-II evolution over `p × p` matrices with entries
in a commutative ring `𝕜`, the characteristic polynomial of the flattened `(n * p) × (n * p)`
spectral matrix `𝒥_n^(α)` is independent of `α`. -/
theorem IsFiniteHungryTodaII.charpoly_blockToFlat_finiteTodaJ {θ n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜}
    {e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜}
    (h : IsFiniteHungryTodaII θ n q e) (α : ℕ) :
    (blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e α)).charpoly =
      (blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0)).charpoly := by
  let u : (Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜))ˣ := (isUnit_finiteTodaP e α).unit
  have hu : (u : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) = finiteTodaP e α :=
    IsUnit.unit_spec _
  have hconj :
      finiteTodaJ θ q e α =
        ((u⁻¹ : (Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜))ˣ) :
          Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) *
          finiteTodaJ θ q e 0 * (u : Matrix (Fin n) (Fin n) (Matrix (Fin p) (Fin p) 𝕜)) := by
    rw [h.finiteTodaJ_eq_conj_finiteTodaP α, ← hu, Ring.inverse_unit u]
  let φ := blockToFlatAlgEquiv n p 𝕜
  let uFlat : (Matrix (Fin (n * p)) (Fin (n * p)) 𝕜)ˣ := Units.map φ.toMonoidHom u
  have hmap :
      φ (finiteTodaJ θ q e α) =
        (uFlat⁻¹ : (Matrix (Fin (n * p)) (Fin (n * p)) 𝕜)ˣ).val *
          (φ (finiteTodaJ θ q e 0) * uFlat.val) := by
    rw [hconj, map_mul, map_mul, mul_assoc]; rfl
  rw [hmap, Matrix.charpoly_mul_comm, mul_assoc, Units.mul_inv, mul_one]

end BlockToFlat

/-! ### Generalized block qd-algorithm (inner sweep, outer loop, soundness & uniqueness) -/

section Algorithm

variable {R : Type*} [Ring R]

/-- One inner sweep of the generalized block qd-algorithm over an associative ring `R`: sets
`e'_0 = e'_n = 0`, `q'_0 = q_0 + e_1 - e_0`, and recursively computes
`e'_m = q_m * e_m * Ring.inverse q'_{m - 1}` and `q'_m = q_m + e_{m + 1} - e'_m` for
`1 ≤ m < n`. -/
noncomputable def generalizedBlockQdSweep {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R) :
    (Fin n → R) × (Fin (n + 1) → R) :=
  let step : ℕ → R × R := fun m ↦
    Nat.rec
      (if h0 : 0 < n then (q ⟨0, h0⟩ + e ⟨1, Nat.succ_lt_succ h0⟩ - e 0, 0) else (0, 0))
      (fun k prev ↦
        if hk1 : k + 1 < n then
          let eNew := q ⟨k + 1, hk1⟩ * e ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ * Ring.inverse prev.1
          (q ⟨k + 1, hk1⟩ + e ⟨k + 2, Nat.succ_lt_succ hk1⟩ - eNew, eNew)
        else (0, 0))
      m
  (fun i ↦ (step i.val).1, fun j ↦ if j.val < n then (step j.val).2 else 0)

/-- Left boundary condition `(generalizedBlockQdSweep q e).2 0 = 0`. -/
@[simp, grind =]
theorem generalizedBlockQdSweep_snd_zero {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R) :
    (generalizedBlockQdSweep q e).2 0 = 0 := by
  dsimp [generalizedBlockQdSweep]; split_ifs <;> rfl

/-- Right boundary condition `(generalizedBlockQdSweep q e).2 (Fin.last n) = 0`. -/
@[simp, grind =]
theorem generalizedBlockQdSweep_snd_last {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R) :
    (generalizedBlockQdSweep q e).2 (Fin.last n) = 0 := by
  dsimp [generalizedBlockQdSweep, Fin.last]; rw [ite_eq_right (Nat.lt_irrefl n)]

/-- Initial diagonal update `q'_0 = q_0 + e_1 - e_0` of `generalizedBlockQdSweep`. -/
@[simp, grind =]
theorem generalizedBlockQdSweep_fst_zero {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R)
    (h0 : 0 < n) :
    (generalizedBlockQdSweep q e).1 ⟨0, h0⟩ = q ⟨0, h0⟩ + e ⟨1, Nat.succ_lt_succ h0⟩ - e 0 := by
  dsimp [generalizedBlockQdSweep]; rw [dite_eq_left h0]

/-- Interior subdiagonal update `e'_{i + 1} = q_{i + 1} * e_{i + 1} * Ring.inverse q'_i` of
`generalizedBlockQdSweep`. -/
@[simp, grind =]
theorem generalizedBlockQdSweep_snd_succ {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R)
    {i : Fin n} (hi : i.val + 1 < n) :
    (generalizedBlockQdSweep q e).2 ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ =
      q ⟨i.val + 1, hi⟩ * e ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ *
        Ring.inverse ((generalizedBlockQdSweep q e).1 i) := by
  dsimp [generalizedBlockQdSweep]; rw [ite_eq_left hi, dite_eq_left hi]

/-- Interior diagonal update `q'_{i + 1} = q_{i + 1} + e_{i + 2} - e'_{i + 1}` of
`generalizedBlockQdSweep`. -/
theorem generalizedBlockQdSweep_fst_succ {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R)
    {i : Fin n} (hi : i.val + 1 < n) :
    (generalizedBlockQdSweep q e).1 ⟨i.val + 1, hi⟩ =
      q ⟨i.val + 1, hi⟩ + e ⟨i.val + 2, Nat.succ_lt_succ hi⟩ -
        (generalizedBlockQdSweep q e).2 ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ := by
  rw [generalizedBlockQdSweep_snd_succ q e hi]
  dsimp [generalizedBlockQdSweep]; rw [dite_eq_left hi]

/-- When `e 0 = 0`, `generalizedBlockQdSweep q e` satisfies the additive step equation of the
finite hungry Toda-II system at every index `i : Fin n`. -/
theorem generalizedBlockQdSweep_q_add_e {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R)
    (he0 : e 0 = 0) (i : Fin n) :
    (generalizedBlockQdSweep q e).1 i + (generalizedBlockQdSweep q e).2 i.castSucc =
      q i + e i.succ := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
      have hc0 : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
      rw [hc0, generalizedBlockQdSweep_fst_zero q e hk, generalizedBlockQdSweep_snd_zero,
        he0, sub_zero, add_zero]; rfl
  | succ k =>
      let i₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      have hc : (⟨k + 1, hk⟩ : Fin n).castSucc = ⟨i₀.val + 1, Nat.lt_succ_of_lt hk⟩ := rfl
      rw [hc, generalizedBlockQdSweep_fst_succ q e (i := i₀) hk, sub_add_cancel]; rfl

/-- Whenever the updated pivot `(generalizedBlockQdSweep q e).1 i` is a unit, the updated
subdiagonal entry satisfies the multiplicative step equation of the finite hungry Toda-II
system. -/
theorem generalizedBlockQdSweep_e_mul_q {n : ℕ} (q : Fin n → R) (e : Fin (n + 1) → R)
    {i : Fin n} (hi : i.val + 1 < n) (hu : IsUnit ((generalizedBlockQdSweep q e).1 i)) :
    (generalizedBlockQdSweep q e).2 ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ *
        (generalizedBlockQdSweep q e).1 i =
      q ⟨i.val + 1, hi⟩ * e ⟨i.val + 1, Nat.lt_succ_of_lt hi⟩ := by
  rw [generalizedBlockQdSweep_snd_succ q e hi, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- Soundness and uniqueness of `generalizedBlockQdSweep`: under `e 0 = 0` and invertibility of
the updated interior pivots `q' i` (`i.val + 1 < n`), a pair `(q', e')` satisfies the zero
boundary and step equations of `IsFiniteHungryTodaII` if and only if
`(q', e') = generalizedBlockQdSweep q e`. -/
theorem eq_generalizedBlockQdSweep_iff {n : ℕ} {q q' : Fin n → R} {e e' : Fin (n + 1) → R}
    (he0 : e 0 = 0) (hunit : ∀ (i : Fin n), i.val + 1 < n → IsUnit (q' i)) :
    ((e' 0 = 0 ∧ e' (Fin.last n) = 0) ∧
      (∀ i : Fin n, q' i + e' i.castSucc = q i + e i.succ) ∧
      (∀ (i : Fin n) (h : i.val + 1 < n),
        e' ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ * q' i =
          q ⟨i.val + 1, h⟩ * e ⟨i.val + 1, Nat.lt_succ_of_lt h⟩)) ↔
      (q', e') = generalizedBlockQdSweep q e := by
  constructor
  · rintro ⟨⟨he'0, he'last⟩, hadd, hmul⟩
    have hpair : ∀ (k : ℕ) (hk : k < n),
        q' ⟨k, hk⟩ = (generalizedBlockQdSweep q e).1 ⟨k, hk⟩ ∧
          e' ⟨k, Nat.lt_succ_of_lt hk⟩ =
            (generalizedBlockQdSweep q e).2 ⟨k, Nat.lt_succ_of_lt hk⟩ := by
      intro k
      induction k with
      | zero =>
          intro hk
          refine ⟨?_, ?_⟩
          · have h0 := hadd ⟨0, hk⟩
            have hc0 : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
            rw [hc0, he'0, add_zero] at h0
            rw [generalizedBlockQdSweep_fst_zero q e hk, he0, sub_zero]; exact h0
          · have h0eq : (⟨0, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0eq, he'0, generalizedBlockQdSweep_snd_zero]
      | succ k ih =>
          intro hk1
          have hk : k < n := Nat.lt_of_succ_lt hk1
          rcases ih hk with ⟨hqk, _⟩
          let i₀ : Fin n := ⟨k, hk⟩
          have hu : IsUnit (q' i₀) := hunit i₀ hk1
          have he_eq :
              e' ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ =
                (generalizedBlockQdSweep q e).2 ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ := by
            have hm := congrArg (· * Ring.inverse (q' i₀)) (hmul i₀ hk1)
            dsimp [i₀] at hm
            rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at hm
            rw [generalizedBlockQdSweep_snd_succ q e (i := i₀) hk1, ← hqk]; exact hm
          refine ⟨?_, he_eq⟩
          have ha := hadd ⟨k + 1, hk1⟩
          have hc : (⟨k + 1, hk1⟩ : Fin n).castSucc = ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ := rfl
          rw [hc] at ha
          rw [generalizedBlockQdSweep_fst_succ q e (i := i₀) hk1, ← he_eq]
          exact eq_sub_of_add_eq ha
    refine Prod.ext (funext fun ⟨k, hk⟩ ↦ (hpair k hk).1) (funext fun ⟨j, hj⟩ ↦ ?_)
    change e' ⟨j, hj⟩ = (generalizedBlockQdSweep q e).2 ⟨j, hj⟩
    by_cases hjn : j < n
    · exact (hpair j hjn).2
    · have hj_eq : (⟨j, hj⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hj_eq, he'last, generalizedBlockQdSweep_snd_last]
  · intro hEq
    have hq' : q' = (generalizedBlockQdSweep q e).1 := congrArg Prod.fst hEq
    have he' : e' = (generalizedBlockQdSweep q e).2 := congrArg Prod.snd hEq
    subst hq' he'
    exact ⟨⟨generalizedBlockQdSweep_snd_zero q e, generalizedBlockQdSweep_snd_last q e⟩,
      generalizedBlockQdSweep_q_add_e q e he0,
      fun i hi ↦ generalizedBlockQdSweep_e_mul_q q e hi (hunit i hi)⟩

/-- Lax-matrix characterization of `generalizedBlockQdSweep`: under `e 0 = 0`,
`e (Fin.last n) = 0`, and unit updated interior pivots `q' i` (`i.val + 1 < n`), a pair `(q', e')`
satisfies `e' 0 = 0`, `e' (Fin.last n) = 0`, and `ℛ_n(q) ℒ_n(e) = ℒ_n(e') ℛ_n(q')` if and only if
`(q', e') = generalizedBlockQdSweep q e`. -/
theorem finiteTodaR_mul_finiteTodaL_iff_eq_generalizedBlockQdSweep {n : ℕ} {q q' : Fin n → R}
    {e e' : Fin (n + 1) → R} (he0 : e 0 = 0) (heLast : e (Fin.last n) = 0)
    (hunit : ∀ (i : Fin n), i.val + 1 < n → IsUnit (q' i)) :
    ((e' 0 = 0 ∧ e' (Fin.last n) = 0) ∧
      finiteTodaR q * finiteTodaL e = finiteTodaL e' * finiteTodaR q') ↔
      (q', e') = generalizedBlockQdSweep q e := by
  rw [← eq_generalizedBlockQdSweep_iff he0 hunit]
  exact and_congr_right fun hb' ↦ finiteTodaR_mul_finiteTodaL_eq_iff heLast hb'.1

/-- Lax-matrix form of `generalizedBlockQdSweep` soundness: when `e 0 = 0`, `e (Fin.last n) = 0`,
and every updated interior pivot `(generalizedBlockQdSweep q e).1 i` (`i.val + 1 < n`) is a unit,
the sweep output `(q', e')` satisfies `ℛ_n(q) ℒ_n(e) = ℒ_n(e') ℛ_n(q')`. -/
theorem finiteTodaR_mul_finiteTodaL_generalizedBlockQdSweep {n : ℕ} (q : Fin n → R)
    (e : Fin (n + 1) → R) (he0 : e 0 = 0) (heLast : e (Fin.last n) = 0)
    (hunit : ∀ (i : Fin n), i.val + 1 < n → IsUnit ((generalizedBlockQdSweep q e).1 i)) :
    finiteTodaR q * finiteTodaL e =
      finiteTodaL (generalizedBlockQdSweep q e).2 *
        finiteTodaR (generalizedBlockQdSweep q e).1 :=
  ((finiteTodaR_mul_finiteTodaL_iff_eq_generalizedBlockQdSweep
    (q' := (generalizedBlockQdSweep q e).1) (e' := (generalizedBlockQdSweep q e).2)
    he0 heLast hunit).mpr (Prod.eta _).symm).2

/-- Zeroes out the boundary indices `0` and `Fin.last n` of a subdiagonal sequence `e`, matching
the initialization phase of the generalized block qd-algorithm. -/
def zeroTodaBoundary {n : ℕ} (e : Fin (n + 1) → R) : Fin (n + 1) → R :=
  fun j ↦ if j = 0 ∨ j = Fin.last n then 0 else e j

/-- `zeroTodaBoundary e` vanishes at `0`. -/
@[simp, grind =]
theorem zeroTodaBoundary_zero {n : ℕ} (e : Fin (n + 1) → R) :
    zeroTodaBoundary e 0 = 0 := by simp [zeroTodaBoundary]

/-- `zeroTodaBoundary e` vanishes at `Fin.last n`. -/
@[simp, grind =]
theorem zeroTodaBoundary_last {n : ℕ} (e : Fin (n + 1) → R) :
    zeroTodaBoundary e (Fin.last n) = 0 := by simp [zeroTodaBoundary]

/-- One full `θ`-substep outer iteration of the generalized block qd-algorithm, sweeping
`r = 0, 1, …, θ - 1` sequentially and updating `q` and the `r`-th subdiagonal sequence `e r` in
place. -/
noncomputable def generalizedBlockQdOuterStep {θ n : ℕ}
    (state : (Fin n → R) × (Fin θ → Fin (n + 1) → R)) :
    (Fin n → R) × (Fin θ → Fin (n + 1) → R) :=
  Fin.foldl θ
    (fun (st : (Fin n → R) × (Fin θ → Fin (n + 1) → R)) (r : Fin θ) ↦
      let res := generalizedBlockQdSweep st.1 (st.2 r)
      (res.1, fun s ↦ if s = r then res.2 else st.2 s))
    state

/-- Runs `N` outer iterations (each consisting of `θ` inner sweeps) of the generalized block
qd-algorithm after enforcing the boundary condition `e_0^(r) = e_n^(r) = 0`. -/
noncomputable def generalizedBlockQdIter {n : ℕ} (θ N : ℕ) (q₀ : Fin n → R)
    (e₀ : Fin θ → Fin (n + 1) → R) : (Fin n → R) × (Fin θ → Fin (n + 1) → R) :=
  generalizedBlockQdOuterStep^[N] (q₀, fun r ↦ zeroTodaBoundary (e₀ r))

/-- Zero outer iterations of `generalizedBlockQdIter` return `(q₀, zeroTodaBoundary ∘ e₀)`. -/
@[simp, grind =]
theorem generalizedBlockQdIter_zero {n : ℕ} (θ : ℕ) (q₀ : Fin n → R)
    (e₀ : Fin θ → Fin (n + 1) → R) :
    generalizedBlockQdIter θ 0 q₀ e₀ = (q₀, fun r ↦ zeroTodaBoundary (e₀ r)) := rfl

/-- Step recurrence of `generalizedBlockQdIter` across `N + 1` outer iterations. -/
theorem generalizedBlockQdIter_succ {n : ℕ} (θ N : ℕ) (q₀ : Fin n → R)
    (e₀ : Fin θ → Fin (n + 1) → R) :
    generalizedBlockQdIter θ (N + 1) q₀ e₀ =
      generalizedBlockQdOuterStep (generalizedBlockQdIter θ N q₀ e₀) := by
  rw [generalizedBlockQdIter, Function.iterate_succ_apply']; rfl

/-- Any trajectory `(q, e)` generated step-by-step by `(q (α + 1), e (α + θ)) =
generalizedBlockQdSweep (q α) (e α)` from initial subdiagonal blocks satisfying
`e r 0 = 0` and `e r (Fin.last n) = 0` (`r < θ`), with unit interior pivots at every step, solves
`IsFiniteHungryTodaII θ n q e`. -/
theorem isFiniteHungryTodaII_of_generalizedBlockQdSweep {θ n : ℕ}
    {q : ℕ → Fin n → R} {e : ℕ → Fin (n + 1) → R}
    (hb₀ : ∀ r < θ, e r 0 = 0 ∧ e r (Fin.last n) = 0)
    (hstep : ∀ α, (q (α + 1), e (α + θ)) = generalizedBlockQdSweep (q α) (e α))
    (hunit : ∀ α (i : Fin n), i.val + 1 < n → IsUnit (q (α + 1) i)) :
    IsFiniteHungryTodaII θ n q e := by
  have hb : ∀ α, e α 0 = 0 ∧ e α (Fin.last n) = 0 := fun α ↦ by
    by_cases hlt : α < θ
    · exact hb₀ α hlt
    · have he_eq : e α = (generalizedBlockQdSweep (q (α - θ)) (e (α - θ))).2 := by
        have hs := congrArg Prod.snd (hstep (α - θ))
        rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] at hs
      rw [he_eq]
      exact ⟨generalizedBlockQdSweep_snd_zero _ _, generalizedBlockQdSweep_snd_last _ _⟩
  refine ⟨hb, fun α i ↦ ?_, fun α i hi ↦ ?_⟩
  · exact ((eq_generalizedBlockQdSweep_iff (hb α).1 (hunit α)).mpr (hstep α)).2.1 i
  · exact ((eq_generalizedBlockQdSweep_iff (hb α).1 (hunit α)).mpr (hstep α)).2.2 i hi

end Algorithm

/-! ### Non-commutative inhabitation witness and Section 5 numerical examples -/

section Examples

/-- There exist genuinely non-commuting `2 × 2` integer matrix sequences `(q, e)` solving the
finite non-commutative hungry Toda-II system `IsFiniteHungryTodaII 2 2 q e` with
`e 0 1 * q 0 0 ≠ q 0 0 * e 0 1`. -/
theorem exists_noncomm_isFiniteHungryTodaII :
    ∃ (q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ),
      IsFiniteHungryTodaII 2 2 q e ∧ e 0 1 * q 0 0 ≠ q 0 0 * e 0 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ ([[1, 1], [1, 2]].getD i.val []).getD j.val 0
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ ([[0, 1], [0, 1]].getD i.val []).getD j.val 0
  let q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun α i ↦
    if i = 0 then (if α = 0 then A else A + B) else 0
  let e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := fun α j ↦
    if α = 0 ∧ j = 1 then B else 0
  refine ⟨q, e, ⟨fun α ↦ ?_, fun α i ↦ ?_, fun α i hi ↦ ?_⟩, ?_⟩
  · simp [e]
  · fin_cases i
    · cases α <;> simp [q, e]
    · simp [q, e]
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0; simp [q, e]
  · intro hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    revert h00; decide

/-- Initial `3 × 3` diagonal blocks `q_1^(0), …, q_5^(0)` for the first numerical experiment
(`θ = 2`, `n = 5`, `p = 3`). -/
def example1Q0 : Fin 5 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.of fun i j ↦ ([[7, 0, 1], [2, 9, 8], [-3, 1, 3]].getD i.val []).getD j.val 0
  | 1 => Matrix.of fun i j ↦ ([[8, 5, 1], [1, 8, 2], [2, 0, 10]].getD i.val []).getD j.val 0
  | 2 => Matrix.of fun i j ↦ ([[5, 1, 1], [2, 7, -6], [0, 3, 8]].getD i.val []).getD j.val 0
  | 3 => Matrix.of fun i j ↦ ([[6, 0, 2], [0, 8, 1], [3, 3, 5]].getD i.val []).getD j.val 0
  | 4 => Matrix.of fun i j ↦ ([[5, 0, 1], [1, 5, 6], [2, 1, -10]].getD i.val []).getD j.val 0

/-- Initial `3 × 3` subdiagonal blocks `e_m^(0)` and `e_m^(1)` (`0 ≤ m ≤ 5`, with zero boundary
blocks at `m = 0` and `m = 5`) for the first numerical experiment (`θ = 2`, `n = 5`, `p = 3`). -/
def example1E : Fin 2 → Fin 6 → Matrix (Fin 3) (Fin 3) ℤ
  | 0, 1 => Matrix.of fun i j ↦ ([[8, 1, 1], [10, 8, 2], [2, 0, 9]].getD i.val []).getD j.val 0
  | 0, 2 => Matrix.of fun i j ↦ ([[9, 5, 1], [1, 6, 0], [1, 1, 3]].getD i.val []).getD j.val 0
  | 0, 3 => Matrix.of fun i j ↦ ([[6, 0, -2], [-2, 4, 1], [6, 1, 10]].getD i.val []).getD j.val 0
  | 0, 4 => Matrix.of fun i j ↦ ([[15, 0, 2], [0, 4, 1], [10, 2, 8]].getD i.val []).getD j.val 0
  | 1, 1 => Matrix.of fun i j ↦ ([[2, -1, 3], [2, 2, 2], [1, 4, 3]].getD i.val []).getD j.val 0
  | 1, 2 => Matrix.of fun i j ↦ ([[1, 0, 3], [2, 6, 3], [3, -5, 10]].getD i.val []).getD j.val 0
  | 1, 3 => Matrix.of fun i j ↦ ([[6, 0, 1], [0, 8, 0], [3, 0, 10]].getD i.val []).getD j.val 0
  | 1, 4 => Matrix.of fun i j ↦ ([[4, 0, 6], [1, 4, 1], [-3, 0, 2]].getD i.val []).getD j.val 0
  | _, _ => 0

/-- The flattened `15 × 15` integer spectral matrix `𝒥_5^(0) = ℒ_5^(0) ℒ_5^(1) ℛ_5^(0)` computed
from `example1Q0` and `example1E`. -/
def example1J0Flat : Matrix (Fin 15) (Fin 15) ℤ :=
  blockToFlatAlgEquiv 5 3 ℤ
    (finiteTodaJ 2 (fun _ ↦ example1Q0)
      (fun α ↦ if h : α < 2 then example1E ⟨α, h⟩ else 0) 0)

/-- The `15 × 15` integer matrix displayed verbatim in the first numerical experiment of
`arXiv:2404.13492v1`. -/
def example1PaperDisplayed : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j ↦
    ([ [7, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [2, 9, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [-3, 1, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [58, 4, 22, 18, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0],
       [92, 94, 104, 13, 18, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0],
       [-7, 48, 71, 5, 4, 22, 0, 0, 1, 0, 0, 0, 0, 0, 0],
       [93, 85, 189, 122, 95, 100, 15, 6, 5, 1, 0, 0, 0, 0, 0],
       [75, 114, 147, 56, 122, 72, 5, 19, -3, 0, 1, 0, 0, 0, 0],
       [33, 31, 153, 61, 1, 140, 4, -1, 21, 0, 0, 1, 0, 0, 0],
       [0, 0, 0, 6, 80, 0, 60, 19, 2, 18, 0, 1, 1, 0, 0],
       [0, 0, 0, 123, 197, 207, 23, 104, -50, -2, 20, 2, 0, 1, 0],
       [0, 0, 0, 502, -162, 1160, 85, 32, 284, 12, 4, 25, 0, 0, 1],
       [0, 0, 0, 0, 0, 0, 480, 201, 376, 234, 24, 113, 24, 0, 9],
       [0, 0, 0, 0, 0, 0, 79, 257, -109, 15, 102, 30, 2, 13, 8],
       [0, 0, 0, 0, 0, 0, 452, 466, 708, 156, 62, 156, 9, 3, 0] ].getD i.val []).getD j.val 0

private def fastTodaL {n : ℕ} {R : Type*} [Zero R] [One R] (e : Fin (n + 1) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 1 then e j.succ else 0

private def fastTodaR {n : ℕ} {R : Type*} [Zero R] [One R] (q : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then q i else if j.val = i.val + 1 then 1 else 0

private lemma finiteTodaL_eq_fastTodaL {n : ℕ} {R : Type*} [Ring R] (e : Fin (n + 1) → R) :
    finiteTodaL e = fastTodaL e := by ext i j; exact finiteTodaL_apply e i j

private lemma finiteTodaR_eq_fastTodaR {n : ℕ} {R : Type*} [Ring R] (q : Fin n → R) :
    finiteTodaR q = fastTodaR q := by ext i j; exact finiteTodaR_apply q i j

private lemma example1J0Flat_eq_fast :
    example1J0Flat =
      blockToFlatAlgEquiv 5 3 ℤ
        ((fastTodaL (example1E 0) * fastTodaL (example1E 1)) * fastTodaR example1Q0) := by
  rw [example1J0Flat, finiteTodaJ_def, finiteTodaLProd_succ, finiteTodaLProd_succ,
    finiteTodaLProd_zero, one_mul]
  simp only [Nat.zero_add, Nat.reduceLT, dite_true, finiteTodaL_eq_fastTodaL,
    finiteTodaR_eq_fastTodaR]
  rfl

/-- At `0`-indexed entry `(8, 1)` (`1`-indexed `(9, 2)`), the exact product `example1J0Flat`
evaluates to `131`, whereas the displayed matrix `example1PaperDisplayed` prints `31`. -/
theorem example1J0Flat_apply_eight_one :
    example1J0Flat ⟨8, by omega⟩ ⟨1, by omega⟩ = 131 ∧
      example1PaperDisplayed ⟨8, by omega⟩ ⟨1, by omega⟩ = 31 := by
  rw [example1J0Flat_eq_fast]
  decide

/-- Outside the single `0`-indexed entry `(8, 1)`, `example1J0Flat` and `example1PaperDisplayed`
agree at all remaining `224` entries. -/
theorem example1J0Flat_eq_except_eight_one :
    ∀ i j : Fin 15, (i, j) ≠ (⟨8, by omega⟩, ⟨1, by omega⟩) →
      example1J0Flat i j = example1PaperDisplayed i j := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
  have hij : ¬(i = 8 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  rw [example1J0Flat_eq_fast]
  revert i hi j hj hij
  decide

/-- Initial `2 × 2` diagonal blocks `q_1^(0), …, q_4^(0)` for the second numerical experiment
(`θ = 3`, `n = 4`, `p = 2`). -/
def example2Q0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ ([[4, 4], [1, 2]].getD i.val []).getD j.val 0
  | 1 => Matrix.of fun i j ↦ ([[5, 6], [1, 6]].getD i.val []).getD j.val 0
  | 2 => Matrix.of fun i j ↦ ([[2, 1], [2, 10]].getD i.val []).getD j.val 0
  | 3 => Matrix.of fun i j ↦ ([[7, -2], [1, 8]].getD i.val []).getD j.val 0

/-- Initial `2 × 2` subdiagonal blocks `e_m^(0)`, `e_m^(1)`, and `e_m^(2)` (`0 ≤ m ≤ 4`, with
zero boundary blocks at `m = 0` and `m = 4`) for the second numerical experiment
(`θ = 3`, `n = 4`, `p = 2`). -/
def example2E : Fin 3 → Fin 5 → Matrix (Fin 2) (Fin 2) ℤ
  | 0, 1 => Matrix.of fun i j ↦ ([[6, 8], [2, 8]].getD i.val []).getD j.val 0
  | 0, 2 => Matrix.of fun i j ↦ ([[8, -3], [1, 12]].getD i.val []).getD j.val 0
  | 0, 3 => Matrix.of fun i j ↦ ([[1, 3], [-5, 1]].getD i.val []).getD j.val 0
  | 1, 1 => Matrix.of fun i j ↦ ([[1, 2], [-2, 8]].getD i.val []).getD j.val 0
  | 1, 2 => Matrix.of fun i j ↦ ([[8, 2], [3, 12]].getD i.val []).getD j.val 0
  | 1, 3 => Matrix.of fun i j ↦ ([[10, -4], [3, 12]].getD i.val []).getD j.val 0
  | 2, 1 => Matrix.of fun i j ↦ ([[1, 2], [0, 1]].getD i.val []).getD j.val 0
  | 2, 2 => Matrix.of fun i j ↦ ([[3, 4], [1, 6]].getD i.val []).getD j.val 0
  | 2, 3 => Matrix.of fun i j ↦ ([[1, 2], [1, 3]].getD i.val []).getD j.val 0
  | _, _ => 0

/-- The flattened `8 × 8` integer spectral matrix
`𝒥_4^(0) = ℒ_4^(0) ℒ_4^(1) ℒ_4^(2) ℛ_4^(0)` computed from `example2Q0` and `example2E`. -/
def example2J0Flat : Matrix (Fin 8) (Fin 8) ℤ :=
  blockToFlatAlgEquiv 4 2 ℤ
    (finiteTodaJ 3 (fun _ ↦ example2Q0)
      (fun α ↦ if h : α < 3 then example2E ⟨α, h⟩ else 0) 0)

/-- The `8 × 8` integer matrix displayed verbatim in the second numerical experiment of
`arXiv:2404.13492v1`. -/
def example2PaperDisplayed : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    ([ [4, 4, 1, 0, 0, 0, 0, 0],
       [1, 2, 0, 1, 0, 0, 0, 0],
       [44, 56, 13, 18, 1, 0, 0, 0],
       [17, 34, 1, 23, 0, 1, 0, 0],
       [143, 166, 128, 155, 21, 4, 1, 0],
       [54, 184, 36, 340, 7, 40, 0, 1],
       [140, 212, 338, 822, 75, 98, 19, -1],
       [-220, -292, -115, 180, 0, 231, 0, 24] ].getD i.val []).getD j.val 0

private lemma example2J0Flat_eq_fast :
    example2J0Flat =
      blockToFlatAlgEquiv 4 2 ℤ
        ((fastTodaL (example2E 0) * fastTodaL (example2E 1) * fastTodaL (example2E 2)) *
          fastTodaR example2Q0) := by
  rw [example2J0Flat, finiteTodaJ_def, finiteTodaLProd_succ, finiteTodaLProd_succ,
    finiteTodaLProd_succ, finiteTodaLProd_zero, one_mul]
  simp only [Nat.zero_add, Nat.reduceLT, dite_true, finiteTodaL_eq_fastTodaL,
    finiteTodaR_eq_fastTodaR]
  rfl

/-- The flattened spectral product `example2J0Flat` matches the displayed `8 × 8` matrix
`example2PaperDisplayed` at all `64` entries. -/
theorem example2J0Flat_eq_paperDisplayed :
    example2J0Flat = example2PaperDisplayed := by
  rw [example2J0Flat_eq_fast]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  revert i hi j hj
  decide

end Examples

end Papers.arxiv_2404_13492

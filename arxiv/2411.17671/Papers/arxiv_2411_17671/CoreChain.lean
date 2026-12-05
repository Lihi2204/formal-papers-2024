module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17671.CoreBlock

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descending Core Chains, Turnovers, and Unitary Upper Hessenberg Factorization

This module formalizes under standard Lean axioms the compact descending core-chain calculus,
right-to-left and left-to-right turnovers, top and bottom boundary fusions, and the constructive
converse factorization of every unitary upper Hessenberg matrix used in the RQR eigenvalue
algorithm of Camps, Mach, Vandebril, and Watkins (`arXiv:2411.17671`).

## Main declarations

* `Papers.arxiv_2411_17671.DescendingCores`: compact `2n`-parameter descending core sequence
  `U = U₀ * U₁ * ... * U_{n-1}` representing an `(n + 1) × (n + 1)` unitary upper Hessenberg
  matrix, with unitary group membership, `det = 1`, upper Hessenberg proof, and exact entry
  formulas (first column, diagonal, subdiagonal, superdiagonal corner, and `2 × 2` pole subpencil).
* `Papers.arxiv_2411_17671.turnoverRL`, `Papers.arxiv_2411_17671.turnoverLR`: constructive
  `3 × 3` unitary core turnovers (`A₀ * B₁ * Z₀ = Q₁ * A₀' * B₁'` and
  `Q₁ * A₀ * B₁ = A₀' * B₁' * Z₀`) over any `RCLike` scalar field.
* `Papers.arxiv_2411_17671.DescendingCores.applyRightCore`,
  `Papers.arxiv_2411_17671.DescendingCores.applyLeftCore`,
  `Papers.arxiv_2411_17671.DescendingCores.fuseTop`,
  `Papers.arxiv_2411_17671.DescendingCores.fuseBottom`: chain-level turnovers extracting left or
  right cores and exact boundary fusions at indices `0` and `n - 1`.
* `Papers.arxiv_2411_17671.DescendingCores.ofUnitaryHessenberg`,
  `Papers.arxiv_2411_17671.exists_descendingCores_of_unitary_isUpperHessenberg`,
  `Papers.arxiv_2411_17671.exists_descendingCores_of_unitary_isUpperHessenberg_det_one`:
  constructive factorization of every `(n + 1) × (n + 1)` unitary upper Hessenberg matrix into a
  `DescendingCores` product times a final unit-modulus phase at `(n, n)` (or an exact
  `DescendingCores` product when `det = 1`).

## Source correspondence

* `rqr.tex`, Section 2:
  * Equation `(2.1)` and lines 185–201: `DescendingCores`, `DescendingCores.toMatrix`,
    `DescendingCores.ofUnitaryHessenberg`,
    `exists_descendingCores_of_unitary_isUpperHessenberg`.
  * Equation `(2.3)` and lines 260–268, 510–514: subdiagonal, diagonal, first-column, and
    corner entry formulas for `DescendingCores.toMatrix`.
  * Lines 224–252, 285–363, 401–476: `turnoverRL`, `turnoverLR`,
    `DescendingCores.applyRightCore`, `DescendingCores.applyLeftCore`.
  * Lines 504–544: `DescendingCores.fuseTop`, `DescendingCores.fuseBottom`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Descending Core Chains (`DescendingCores`) -/

section DescendingCoresDef

/-- Compact `2n`-parameter representation of an `(n + 1) × (n + 1)` unitary upper Hessenberg
matrix `U = U₀ * U₁ * ... * U_{n-1}` as a descending sequence of unitary `coreMatrix` factors. -/
structure DescendingCores (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Cosine parameter `cₖ` of the `k`-th core transformation. -/
  c : Fin n → 𝕜
  /-- Sine parameter `sₖ` of the `k`-th core transformation. -/
  s : Fin n → 𝕜
  /-- Normalization condition `cₖ * star cₖ + sₖ * star sₖ = 1` ensuring each factor lies in
  `SU(2)`. -/
  unitary : ∀ k : Fin n, c k * star (c k) + s k * star (s k) = 1

attribute [simp] DescendingCores.unitary

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Extensionality lemma for `DescendingCores`. -/
@[ext]
theorem DescendingCores.ext {U V : DescendingCores n 𝕜} (hc : U.c = V.c) (hs : U.s = V.s) :
    U = V := by
  cases U; cases V; simp only [DescendingCores.mk.injEq]; exact ⟨hc, hs⟩

/-- The `k`-th embedded `(n + 1) × (n + 1)` unitary core matrix `coreMatrix k (U.c k) (U.s k)`. -/
def DescendingCores.factor (U : DescendingCores n 𝕜) (k : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  coreMatrix k (U.c k) (U.s k)

theorem DescendingCores.factor_def (U : DescendingCores n 𝕜) (k : Fin n) :
    U.factor k = coreMatrix k (U.c k) (U.s k) := rfl

theorem DescendingCores.factor_mem_unitaryGroup (U : DescendingCores n 𝕜) (k : Fin n) :
    U.factor k ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 :=
  coreMatrix_mem_unitaryGroup k (U.unitary k)

@[simp, grind =]
theorem DescendingCores.det_factor (U : DescendingCores n 𝕜) (k : Fin n) :
    (U.factor k).det = 1 :=
  det_coreMatrix_of_unitary k (U.unitary k)

/-- Tail sub-chain `U₁ * ... * U_{n-1}` obtained by dropping factor `0`. -/
def DescendingCores.tail (U : DescendingCores (n + 1) 𝕜) : DescendingCores n 𝕜 where
  c k := U.c k.succ
  s k := U.s k.succ
  unitary k := U.unitary k.succ

@[simp, grind =]
theorem DescendingCores.tail_c (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.tail.c k = U.c k.succ := rfl

@[simp, grind =]
theorem DescendingCores.tail_s (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.tail.s k = U.s k.succ := rfl

/-- Leading prefix sub-chain `U₀ * ... * U_{n-2}` obtained by dropping the last factor `n - 1`. -/
def DescendingCores.init (U : DescendingCores (n + 1) 𝕜) : DescendingCores n 𝕜 where
  c k := U.c k.castSucc
  s k := U.s k.castSucc
  unitary k := U.unitary k.castSucc

@[simp, grind =]
theorem DescendingCores.init_c (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.init.c k = U.c k.castSucc := rfl

@[simp, grind =]
theorem DescendingCores.init_s (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.init.s k = U.s k.castSucc := rfl

/-- Prepend a new top core `(c₀, s₀)` onto a descending core chain of length `n`. -/
def DescendingCores.cons (c₀ s₀ : 𝕜) (h₀ : c₀ * star c₀ + s₀ * star s₀ = 1)
    (U : DescendingCores n 𝕜) : DescendingCores (n + 1) 𝕜 where
  c := Fin.cases c₀ U.c
  s := Fin.cases s₀ U.s
  unitary k := by cases k using Fin.cases with | zero => exact h₀ | succ k' => exact U.unitary k'

@[simp, grind =]
theorem DescendingCores.cons_c_zero (c₀ s₀ : 𝕜) (h₀ : c₀ * star c₀ + s₀ * star s₀ = 1)
    (U : DescendingCores n 𝕜) : (U.cons c₀ s₀ h₀).c 0 = c₀ := rfl

@[simp, grind =]
theorem DescendingCores.cons_s_zero (c₀ s₀ : 𝕜) (h₀ : c₀ * star c₀ + s₀ * star s₀ = 1)
    (U : DescendingCores n 𝕜) : (U.cons c₀ s₀ h₀).s 0 = s₀ := rfl

@[simp, grind =]
theorem DescendingCores.tail_cons (c₀ s₀ : 𝕜) (h₀ : c₀ * star c₀ + s₀ * star s₀ = 1)
    (U : DescendingCores n 𝕜) : (U.cons c₀ s₀ h₀).tail = U := rfl

/-- Append a new bottom core `(cₙ, sₙ)` onto a descending core chain of length `n`. -/
def DescendingCores.snoc (U : DescendingCores n 𝕜) (cₙ sₙ : 𝕜)
    (hₙ : cₙ * star cₙ + sₙ * star sₙ = 1) : DescendingCores (n + 1) 𝕜 where
  c := Fin.snoc U.c cₙ
  s := Fin.snoc U.s sₙ
  unitary k := by
    cases k using Fin.lastCases with
    | last => simp [hₙ]
    | cast k' => simp [U.unitary k']

@[simp, grind =]
theorem DescendingCores.snoc_c_last (U : DescendingCores n 𝕜) (cₙ sₙ : 𝕜)
    (hₙ : cₙ * star cₙ + sₙ * star sₙ = 1) :
    (U.snoc cₙ sₙ hₙ).c (Fin.last n) = cₙ := by
  simp [DescendingCores.snoc]

@[simp, grind =]
theorem DescendingCores.snoc_s_last (U : DescendingCores n 𝕜) (cₙ sₙ : 𝕜)
    (hₙ : cₙ * star cₙ + sₙ * star sₙ = 1) :
    (U.snoc cₙ sₙ hₙ).s (Fin.last n) = sₙ := by
  simp [DescendingCores.snoc]

@[simp, grind =]
theorem DescendingCores.init_snoc (U : DescendingCores n 𝕜) (cₙ sₙ : 𝕜)
    (hₙ : cₙ * star cₙ + sₙ * star sₙ = 1) :
    (U.snoc cₙ sₙ hₙ).init = U := by
  ext k <;> simp [DescendingCores.snoc]

/-- Matrix product `U₀ * U₁ * ... * U_{n-1}` of a descending core chain in dimension `n + 1`. -/
def DescendingCores.toMatrix :
    ∀ {n : ℕ}, DescendingCores n 𝕜 → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜
  | 0, _ => 1
  | _ + 1, U => coreMatrix 0 (U.c 0) (U.s 0) * liftTop U.tail.toMatrix

@[simp, grind =]
theorem DescendingCores.toMatrix_zero (U : DescendingCores 0 𝕜) : U.toMatrix = 1 := rfl

@[simp, grind =]
theorem DescendingCores.toMatrix_succ (U : DescendingCores (n + 1) 𝕜) :
    U.toMatrix = coreMatrix 0 (U.c 0) (U.s 0) * liftTop U.tail.toMatrix := rfl

/-- Coercion from `DescendingCores` to matrices. -/
instance : Coe (DescendingCores n 𝕜) (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) where
  coe := DescendingCores.toMatrix

private lemma liftTop_liftBot {m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin m) R) :
    liftTop (liftBot M) = liftBot (liftTop M) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    cases j using Fin.cases with
    | zero =>
      rw [liftTop_zero_zero, h0, liftBot_castSucc_castSucc, liftTop_zero_zero]
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [liftTop_zero_succ, h0, hl, liftBot_castSucc_last]
      | cast j'' =>
        have hs : j''.castSucc.succ = j''.succ.castSucc := rfl
        rw [liftTop_zero_succ, h0, hs, liftBot_castSucc_castSucc, liftTop_zero_succ]
  | succ i' =>
    cases i' using Fin.lastCases with
    | last =>
      have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
      cases j using Fin.cases with
      | zero =>
        have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [liftTop_succ_zero, hl, h0, liftBot_last_castSucc]
      | succ j' =>
        cases j' using Fin.lastCases with
        | last => rw [liftTop_succ_succ, hl, liftBot_last_last, liftBot_last_last]
        | cast j'' =>
          have hs : j''.castSucc.succ = j''.succ.castSucc := rfl
          rw [liftTop_succ_succ, hl, hs, liftBot_last_castSucc, liftBot_last_castSucc]
    | cast i'' =>
      have hsi : i''.castSucc.succ = i''.succ.castSucc := rfl
      cases j using Fin.cases with
      | zero =>
        have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [liftTop_succ_zero, hsi, h0, liftBot_castSucc_castSucc, liftTop_succ_zero]
      | succ j' =>
        cases j' using Fin.lastCases with
        | last =>
          have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [liftTop_succ_succ, hsi, hl, liftBot_castSucc_last, liftBot_castSucc_last]
        | cast j'' =>
          have hsj : j''.castSucc.succ = j''.succ.castSucc := rfl
          rw [liftTop_succ_succ, hsi, hsj, liftBot_castSucc_castSucc, liftBot_castSucc_castSucc,
            liftTop_succ_succ]

/-- Bottom-recursive formula `U.toMatrix = liftBot U.init.toMatrix * U.factor (Fin.last n)`. -/
theorem DescendingCores.toMatrix_eq_liftBot_mul (U : DescendingCores (n + 1) 𝕜) :
    U.toMatrix = liftBot U.init.toMatrix * coreMatrix (Fin.last n) (U.c (Fin.last n))
      (U.s (Fin.last n)) := by
  induction n with
  | zero =>
    rw [DescendingCores.toMatrix_succ, DescendingCores.toMatrix_zero, liftTop_one, Matrix.mul_one,
      DescendingCores.toMatrix_zero, liftBot_one, Matrix.one_mul]
    rfl
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ, ih U.tail, liftTop_mul, liftTop_coreMatrix]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have htail_c : U.tail.c (Fin.last m) = U.c (Fin.last (m + 1)) := rfl
    have htail_s : U.tail.s (Fin.last m) = U.s (Fin.last (m + 1)) := rfl
    have hinit_c0 : U.init.c 0 = U.c 0 := rfl
    have hinit_s0 : U.init.s 0 = U.s 0 := rfl
    have hinit_tail : U.init.tail = U.tail.init := by ext k <;> rfl
    rw [hlast, htail_c, htail_s, ← Matrix.mul_assoc]
    congr 1
    rw [DescendingCores.toMatrix_succ, liftBot_mul, liftBot_coreMatrix, hinit_c0, hinit_s0,
      hinit_tail, liftTop_liftBot]
    rfl

end DescendingCoresDef

section DescendingCoresOne

/-- Trivial descending core chain (`c = 1`, `s = 0`), representing the identity matrix. -/
def DescendingCores.one (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] : DescendingCores n 𝕜 where
  c _ := 1
  s _ := 0
  unitary _ := by simp

@[simp, grind =]
theorem DescendingCores.one_toMatrix (n : ℕ) {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] :
    (DescendingCores.one n 𝕜).toMatrix = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ]
    have htail : (DescendingCores.one (m + 1) 𝕜).tail = DescendingCores.one m 𝕜 := rfl
    rw [htail, ih]
    simp [DescendingCores.one]

end DescendingCoresOne

section DescendingCoresDef

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Every `U : DescendingCores n 𝕜` defines a unitary matrix in `Matrix.unitaryGroup`. -/
theorem DescendingCores.mem_unitaryGroup (U : DescendingCores n 𝕜) :
    U.toMatrix ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 := by
  induction n with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ]
    exact Submonoid.mul_mem _ (coreMatrix_mem_unitaryGroup 0 (U.unitary 0))
      (liftTop_mem_unitaryGroup_iff.mpr (ih U.tail))

/-- Right unitary cancellation `U.toMatrix * U.toMatrixᴴ = 1`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_mul_conjTranspose (U : DescendingCores n 𝕜) :
    U.toMatrix * U.toMatrixᴴ = 1 := by
  have h := U.mem_unitaryGroup
  rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h

/-- Left unitary cancellation `U.toMatrixᴴ * U.toMatrix = 1`. -/
@[simp, grind =]
theorem DescendingCores.conjTranspose_mul_toMatrix (U : DescendingCores n 𝕜) :
    U.toMatrixᴴ * U.toMatrix = 1 := by
  have h := U.mem_unitaryGroup
  rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h

/-- Determinant of every descending core chain equals `1`. -/
@[simp, grind =]
theorem DescendingCores.det_toMatrix (U : DescendingCores n 𝕜) : U.toMatrix.det = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ, Matrix.det_mul, det_coreMatrix_of_unitary 0 (U.unitary 0),
      det_liftTop, ih U.tail, mul_one]

/-- Every descending core chain matrix is upper Hessenberg. -/
theorem DescendingCores.isUpperHessenberg (U : DescendingCores n 𝕜) :
    U.toMatrix.IsUpperHessenberg := by
  induction n with
  | zero => exact isUpperHessenberg_one_local
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ]
    exact (isCoreAt_coreMatrix (0 : Fin (m + 1)) (U.c 0)
      (U.s 0)).isUpperHessenberg_left_mul_of_val_zero
      rfl (isUpperHessenberg_liftTop_iff.mpr (ih U.tail))
where
  isUpperHessenberg_one_local {m : ℕ} : (1 : Matrix (Fin m) (Fin m) 𝕜).IsUpperHessenberg :=
    Matrix.isUpperHessenberg_fin_iff.mpr fun _ _ hij ↦
      Matrix.one_apply_ne (Fin.ne_of_gt (by omega))

end DescendingCoresDef

/-! ### 2. Ordered Factor Product and Exact Entry Formulas for `DescendingCores` -/

section DescendingCoresEntries

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Ordered suffix product `Uₖ * U_{k+1} * ... * U_{n-1}` in dimension `n + 1`. -/
def DescendingCores.prodFrom (U : DescendingCores n 𝕜) :
    ∀ k : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜
  | k => if hk : k < n then U.factor ⟨k, hk⟩ * U.prodFrom (k + 1) else 1
termination_by k => n - k

theorem DescendingCores.prodFrom_eq_one_of_le (U : DescendingCores n 𝕜) {k : ℕ} (hk : n ≤ k) :
    U.prodFrom k = 1 := by
  rw [DescendingCores.prodFrom]; simp [Nat.not_lt.mpr hk]

theorem DescendingCores.prodFrom_lt (U : DescendingCores n 𝕜) {k : ℕ} (hk : k < n) :
    U.prodFrom k = U.factor ⟨k, hk⟩ * U.prodFrom (k + 1) := by
  conv_lhs => rw [DescendingCores.prodFrom]; simp [hk]

theorem DescendingCores.prodFrom_tail_eq_liftTop (U : DescendingCores (n + 1) 𝕜) (k : ℕ) :
    liftTop (U.tail.prodFrom k) = U.prodFrom (k + 1) := by
  induction hlen : (n - k) using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    by_cases hk : k < n
    · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
      rw [U.tail.prodFrom_lt hk, U.prodFrom_lt hk1, liftTop_mul]
      have hf : liftTop (U.tail.factor ⟨k, hk⟩) = U.factor ⟨k + 1, hk1⟩ := by
        simp [DescendingCores.factor]
      have hrec : liftTop (U.tail.prodFrom (k + 1)) = U.prodFrom (k + 2) :=
        ih (n - (k + 1)) (by omega) (k + 1) rfl
      rw [hf, hrec]
    · have hk_le : n ≤ k := Nat.not_lt.mp hk
      rw [U.tail.prodFrom_eq_one_of_le hk_le, liftTop_one,
        U.prodFrom_eq_one_of_le (Nat.succ_le_succ hk_le)]

/-- `U.toMatrix` equals the ordered factor product `U.prodFrom 0`. -/
theorem DescendingCores.toMatrix_eq_prodFrom_zero (U : DescendingCores n 𝕜) :
    U.toMatrix = U.prodFrom 0 := by
  induction n with
  | zero => simp [DescendingCores.prodFrom_eq_one_of_le]
  | succ m ih =>
    rw [DescendingCores.toMatrix_succ, ih U.tail, U.prodFrom_tail_eq_liftTop 0,
      U.prodFrom_lt (Nat.succ_pos m)]
    rfl

/-- Prefix product `U₀ * ... * U_{k-1}` in dimension `n + 1`. -/
def DescendingCores.prodTo (U : DescendingCores n 𝕜) :
    ∀ _k : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜
  | 0 => 1
  | k + 1 => U.prodTo k * if hk : k < n then U.factor ⟨k, hk⟩ else 1

@[simp, grind =]
theorem DescendingCores.prodTo_zero (U : DescendingCores n 𝕜) : U.prodTo 0 = 1 := rfl

theorem DescendingCores.prodTo_succ_lt (U : DescendingCores n 𝕜) {k : ℕ} (hk : k < n) :
    U.prodTo (k + 1) = U.prodTo k * U.factor ⟨k, hk⟩ := by
  simp [DescendingCores.prodTo, hk]

theorem DescendingCores.prodTo_mul_prodFrom (U : DescendingCores n 𝕜) (k : ℕ) :
    U.prodTo k * U.prodFrom k = U.toMatrix := by
  induction k with
  | zero => rw [DescendingCores.prodTo_zero, Matrix.one_mul, U.toMatrix_eq_prodFrom_zero]
  | succ k ih =>
    by_cases hk : k < n
    · rw [U.prodTo_succ_lt hk, Matrix.mul_assoc, ← U.prodFrom_lt hk, ih]
    · have hle : n ≤ k := Nat.not_lt.mp hk
      rw [DescendingCores.prodTo, dite_eq_right hk, Matrix.mul_one,
        U.prodFrom_eq_one_of_le (Nat.le_succ_of_le hle)]
      simpa [U.prodFrom_eq_one_of_le hle] using ih

/-- Entry `(0, 0)` of `U.toMatrix` equals `U.c 0`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_apply_zero_zero (U : DescendingCores (n + 1) 𝕜) :
    U.toMatrix 0 0 = U.c 0 := by
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have h1 : (0 : Fin (n + 1)).succ = 1 := rfl
  rw [DescendingCores.toMatrix_succ]
  conv_lhs =>
    rw [h0]
    rw [(isCoreAt_coreMatrix (0 : Fin (n + 1)) (U.c 0) (U.s 0)).mul_apply_castSucc]
  rw [coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ, ← h0, h1,
    liftTop_zero_zero, mul_one, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
    liftTop_succ_zero, mul_zero, add_zero]

/-- Entry `(1, 0)` of `U.toMatrix` equals `U.s 0`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_apply_one_zero (U : DescendingCores (n + 1) 𝕜) :
    U.toMatrix 1 0 = U.s 0 := by
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [DescendingCores.toMatrix_succ]
  conv_lhs =>
    rw [h1]
    rw [(isCoreAt_coreMatrix (0 : Fin (n + 1)) (U.c 0) (U.s 0)).mul_apply_succ]
  rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, ← h0, liftTop_zero_zero,
    mul_one, liftTop_succ_zero, mul_zero, add_zero]

/-- Entries `(i.succ, 0)` for `i ≠ 0` vanish by upper Hessenberg structure. -/
theorem DescendingCores.toMatrix_apply_succ_zero (U : DescendingCores (n + 1) 𝕜) {i : Fin (n + 1)}
    (hi : i ≠ 0) : U.toMatrix i.succ 0 = 0 :=
  (Matrix.isUpperHessenberg_fin_iff.mp U.isUpperHessenberg) i.succ 0
    (by simp [Fin.pos_iff_ne_zero.mpr hi])

/-- First superdiagonal entry `(0, 1)` of `U.toMatrix` equals `-star (U.s 0) * U.c 1`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_apply_zero_one (U : DescendingCores (n + 2) 𝕜) :
    U.toMatrix 0 1 = -star (U.s 0) * U.c 1 := by
  have h0 : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := rfl
  have h1 : (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ := rfl
  rw [DescendingCores.toMatrix_succ]
  conv_lhs =>
    rw [h0]
    rw [(isCoreAt_coreMatrix (0 : Fin (n + 2)) (U.c 0) (U.s 0)).mul_apply_castSucc]
  rw [coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ, ← h0, h1,
    liftTop_zero_succ, mul_zero, zero_add, liftTop_succ_succ, U.tail.toMatrix_apply_zero_zero,
    U.tail_c]
  rfl

/-- Subdiagonal entry `U.toMatrix k.succ k.castSucc = U.s k` for every `k : Fin n`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_subdiag (U : DescendingCores n 𝕜) (k : Fin n) :
    U.toMatrix k.succ k.castSucc = U.s k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero => exact U.toMatrix_apply_one_zero
    | succ k' =>
      have hne0 : (k'.succ.succ : Fin (m + 2)) ≠ (0 : Fin (m + 1)).castSucc :=
        Fin.succ_ne_zero _
      have hne1 : (k'.succ.succ : Fin (m + 2)) ≠ (0 : Fin (m + 1)).succ :=
        Fin.succ_inj.ne.mpr (Fin.succ_ne_zero _)
      rw [DescendingCores.toMatrix_succ,
        (isCoreAt_coreMatrix (0 : Fin (m + 1)) (U.c 0) (U.s 0)).mul_apply_of_ne
          (liftTop U.tail.toMatrix) hne0 hne1 k'.succ.castSucc]
      have hcs : k'.succ.castSucc = k'.castSucc.succ := rfl
      rw [hcs, liftTop_succ_succ, ih U.tail k', U.tail_s]

/-- Bottom-right corner entry
`U.toMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) = star (U.c (Fin.last n))`. -/
@[simp, grind =]
theorem DescendingCores.toMatrix_apply_last_last (U : DescendingCores (n + 1) 𝕜) :
    U.toMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) = star (U.c (Fin.last n)) := by
  induction n with
  | zero =>
    rw [DescendingCores.toMatrix_succ, DescendingCores.toMatrix_zero, liftTop_one, Matrix.mul_one]
    have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h1, coreMatrix_apply_succ_succ]; rfl
  | succ m ih =>
    have hlast : (Fin.last (m + 2) : Fin (m + 3)) = (Fin.last (m + 1)).succ := rfl
    have hne0 : (Fin.last (m + 2) : Fin (m + 3)) ≠ (0 : Fin (m + 2)).castSucc := by
      rw [Fin.castSucc_zero]; intro h; have := congrArg Fin.val h; simp at this
    have hne1 : (Fin.last (m + 2) : Fin (m + 3)) ≠ (0 : Fin (m + 2)).succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [DescendingCores.toMatrix_succ,
      (isCoreAt_coreMatrix (0 : Fin (m + 2)) (U.c 0) (U.s 0)).mul_apply_of_ne
        (liftTop U.tail.toMatrix) hne0 hne1 (Fin.last (m + 2)),
      hlast, liftTop_succ_succ, ih U.tail]
    rfl

/-- Diagonal entry `U.toMatrix k.succ.castSucc k.succ.castSucc = star (U.c k.castSucc) * U.c k.succ`
for every interior index `k : Fin n` (`U : DescendingCores (n + 1) 𝕜`). -/
@[grind =]
theorem DescendingCores.toMatrix_apply_diag_succ (U : DescendingCores (n + 1) 𝕜)
    (k : Fin n) :
    U.toMatrix k.succ.castSucc k.succ.castSucc = star (U.c k.castSucc) * U.c k.succ := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      have hs0 : ((0 : Fin (m + 1)).succ.castSucc : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
      have h0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [DescendingCores.toMatrix_succ]
      conv_lhs =>
        rw [hs0]
        rw [(isCoreAt_coreMatrix (0 : Fin (m + 2)) (U.c 0) (U.s 0)).mul_apply_succ]
      rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ,
        ← h0, liftTop_zero_succ, mul_zero, zero_add, liftTop_succ_succ,
        U.tail.toMatrix_apply_zero_zero, U.tail_c]
      rfl
    | succ k' =>
      have hcs : k'.succ.succ.castSucc = k'.succ.castSucc.succ := rfl
      have hne0 : (k'.succ.succ.castSucc : Fin (m + 3)) ≠ (0 : Fin (m + 2)).castSucc := by
        rw [hcs, Fin.castSucc_zero]; exact Fin.succ_ne_zero _
      have hne1 : (k'.succ.succ.castSucc : Fin (m + 3)) ≠ (0 : Fin (m + 2)).succ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [DescendingCores.toMatrix_succ,
        (isCoreAt_coreMatrix (0 : Fin (m + 2)) (U.c 0) (U.s 0)).mul_apply_of_ne
          (liftTop U.tail.toMatrix) hne0 hne1 _]
      rw [hcs, liftTop_succ_succ, ih U.tail k', U.tail_c, U.tail_c]
      rfl

/-- Bottom superdiagonal entry `(Fin.last (n + 1)).castSucc (Fin.last (n + 2))` of
`U : DescendingCores (n + 2) 𝕜`. -/
theorem DescendingCores.toMatrix_apply_last_castSucc_last (U : DescendingCores (n + 2) 𝕜) :
    U.toMatrix (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) =
      star (U.c (Fin.last n).castSucc) * (-star (U.s (Fin.last (n + 1)))) := by
  induction n with
  | zero =>
    have h01 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = (0 : Fin 2).succ := by ext; simp
    have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    have h02 : (Fin.last 2 : Fin 3) = (Fin.last 1 : Fin 2).succ := rfl
    have h10 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h11 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [DescendingCores.toMatrix_succ]
    conv_lhs =>
      rw [h01]
      rw [(isCoreAt_coreMatrix (0 : Fin 2) (U.c 0) (U.s 0)).mul_apply_succ]
    rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, ← h0, h02,
      liftTop_zero_succ, mul_zero, zero_add, liftTop_succ_succ,
      DescendingCores.toMatrix_succ, DescendingCores.toMatrix_zero, liftTop_one, Matrix.mul_one,
      h10, h11, coreMatrix_apply_castSucc_succ]
    rfl
  | succ m ih =>
    have hne0 : ((Fin.last (m + 2)).castSucc : Fin (m + 4)) ≠ (0 : Fin (m + 3)).castSucc := by
      rw [Fin.castSucc_zero]; intro h; have := congrArg Fin.val h; simp at this
    have hne1 : ((Fin.last (m + 2)).castSucc : Fin (m + 4)) ≠ (0 : Fin (m + 3)).succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hlast_cast : (Fin.last (m + 2) : Fin (m + 3)).castSucc =
        (Fin.last (m + 1)).castSucc.succ := rfl
    have hlast_succ : (Fin.last (m + 3) : Fin (m + 4)) = (Fin.last (m + 2)).succ := rfl
    rw [DescendingCores.toMatrix_succ,
      (isCoreAt_coreMatrix (0 : Fin (m + 3)) (U.c 0) (U.s 0)).mul_apply_of_ne
        (liftTop U.tail.toMatrix) hne0 hne1 _,
      hlast_cast, hlast_succ, liftTop_succ_succ, ih U.tail]
    rfl

/-- Entries of the `2 × 2` pole subpencil of `U.toMatrix` at index `k : Fin n`
(`U : DescendingCores (n + 1) 𝕜`), matching equation `(2.3)` of the source paper:
`[[sₖ, star cₖ * c_{k+1}], [0, s_{k+1}]]`. -/
theorem DescendingCores.poleSubpencil_entries (U : DescendingCores (n + 1) 𝕜) (k : Fin n) :
    U.toMatrix k.succ.castSucc k.castSucc.castSucc = U.s k.castSucc ∧
      U.toMatrix k.succ.castSucc k.succ.castSucc = star (U.c k.castSucc) * U.c k.succ ∧
      U.toMatrix k.succ.succ k.castSucc.castSucc = 0 ∧
      U.toMatrix k.succ.succ k.succ.castSucc = U.s k.succ := by
  refine ⟨?_, U.toMatrix_apply_diag_succ k, ?_, ?_⟩
  · exact U.toMatrix_subdiag k.castSucc
  · exact (Matrix.isUpperHessenberg_fin_iff.mp U.isUpperHessenberg) k.succ.succ k.castSucc.castSucc
      (by simp)
  · have hcs : k.succ.castSucc = k.castSucc.succ := rfl
    rw [hcs]
    exact U.toMatrix_subdiag k.succ

end DescendingCoresEntries

/-! ### 3. Constructive Unitary Upper Hessenberg Factorization (`ofUnitaryHessenberg`) -/

section Factorization

variable {n : ℕ} {𝕜 : Type*}

/-- Diagonal phase vector `(1, ..., 1, d)` on `Fin (n + 1)` placing a single phase `d` at
`Fin.last n`. -/
def lastPhase (n : ℕ) (d : 𝕜) [One 𝕜] : Fin (n + 1) → 𝕜 :=
  fun i ↦ if i = Fin.last n then d else 1

@[simp, grind =]
theorem lastPhase_one (n : ℕ) [One 𝕜] : lastPhase n (1 : 𝕜) = fun _ ↦ 1 := by
  ext i; simp [lastPhase]

@[simp, grind =]
theorem lastPhase_last (n : ℕ) (d : 𝕜) [One 𝕜] : lastPhase n d (Fin.last n) = d := by
  simp [lastPhase]

theorem lastPhase_castSucc (n : ℕ) (d : 𝕜) [One 𝕜] (i : Fin n) :
    lastPhase n d i.castSucc = 1 := by
  simp [lastPhase, (Fin.castSucc_lt_last i).ne]

theorem liftTop_diagonal_lastPhase (m : ℕ) (d : 𝕜) [CommRing 𝕜] :
    liftTop (Matrix.diagonal (lastPhase m d)) = Matrix.diagonal (lastPhase (m + 1) d) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [lastPhase, hne]
    | succ j' =>
      have hne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp [hne]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      have hne : i'.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero i'
      simp [hne]
    | succ j' =>
      by_cases hij : i' = j'
      · subst hij; simp [lastPhase]
      · simp [hij, Fin.succ_inj.not.mpr hij]

/-- Determinant of the diagonal phase matrix `Matrix.diagonal (lastPhase n d)`. -/
@[grind =]
theorem det_diagonal_lastPhase (n : ℕ) (d : 𝕜) [CommRing 𝕜] :
    (Matrix.diagonal (lastPhase n d)).det = d := by
  rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
  have hprod : ∏ i : Fin n, lastPhase n d i.castSucc = 1 :=
    Finset.prod_eq_one fun i _ ↦ lastPhase_castSucc n d i
  rw [hprod, one_mul, lastPhase_last]

/-- Result of factoring an `(n + 1) × (n + 1)` unitary upper Hessenberg matrix `U`:
a `DescendingCores n 𝕜` chain `cores` and a unit-modulus bottom-right phase `phase` such that
`U = cores.toMatrix * Matrix.diagonal (lastPhase n phase)`. -/
structure UnitaryHessenbergFactorization (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Descending core chain of `n` `SU(2)` transformations. -/
  cores : DescendingCores n 𝕜
  /-- Bottom-right diagonal unit-modulus phase `d` (`d * star d = 1`). -/
  phase : 𝕜
  /-- Unit-modulus condition `d * star d = 1`. -/
  phase_unitary : phase * star phase = 1

variable [RCLike 𝕜]

lemma conjTranspose_mem_unitaryGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) 𝕜) : Qᴴ ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
  have hQ' : Qᴴ * Q = 1 := by
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hQ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact hQ'

lemma elimLeftBottom_step {m : ℕ} {U : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 2)) 𝕜) (hH : U.IsUpperHessenberg) :
    let p := elimLeftBottom (U 0 0) (U 1 0)
    let R := (coreMatrix (0 : Fin (m + 1)) p.1 p.2)ᴴ * U
    (p.1 * star p.1 + p.2 * star p.2 = 1) ∧
      R = liftTop (R.submatrix Fin.succ Fin.succ) ∧
      (R.submatrix Fin.succ Fin.succ) ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜 ∧
      (R.submatrix Fin.succ Fin.succ).IsUpperHessenberg := by
  intro p R
  have hp : p.1 * star p.1 + p.2 * star p.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
  have hQ_unit : coreMatrix (0 : Fin (m + 1)) p.1 p.2 ∈ Matrix.unitaryGroup (Fin (m + 2)) 𝕜 :=
    coreMatrix_mem_unitaryGroup 0 hp
  have hR_unit : R ∈ Matrix.unitaryGroup (Fin (m + 2)) 𝕜 :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hQ_unit) hU
  have hR_hess : R.IsUpperHessenberg := by
    simpa only [R, conjTranspose_coreMatrix] using
      (isCoreAt_coreMatrix (0 : Fin (m + 1)) (star p.1)
        (-p.2)).isUpperHessenberg_left_mul_of_val_zero rfl hH
  have hR_col : ∀ i : Fin (m + 1), R i.succ 0 = 0 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      have h00 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      have h01 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
      rw [show R = (coreMatrix (0 : Fin (m + 1)) p.1 p.2)ᴴ * U from rfl, conjTranspose_coreMatrix]
      conv_lhs =>
        rw [Fin.succ_zero_eq_one, h01]
        rw [(isCoreAt_coreMatrix (0 : Fin (m + 1)) (star p.1) (-p.2)).mul_apply_succ]
      rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, ← h00, ← h01]
      have hact : ((coreBlock p.1 p.2)ᴴ *ᵥ ![U 0 0, U 1 0]) 1 = 0 := by
        rw [conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coreBlock_apply_zero_one,
        coreBlock_apply_one_one, p] using hact
    | succ i' =>
      exact (Matrix.isUpperHessenberg_fin_iff.mp hR_hess) i'.succ.succ 0 (by simp)
  have hR00_real : R 0 0 = ((hypotNorm (U 0 0) (U 1 0) : ℝ) : 𝕜) := by
    have h00 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    have h01 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
    rw [show R = (coreMatrix (0 : Fin (m + 1)) p.1 p.2)ᴴ * U from rfl, conjTranspose_coreMatrix]
    conv_lhs =>
      rw [h00]
      rw [(isCoreAt_coreMatrix (0 : Fin (m + 1)) (star p.1) (-p.2)).mul_apply_castSucc]
    rw [coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_castSucc_succ, ← h00, ← h01]
    have hact : ((coreBlock p.1 p.2)ᴴ *ᵥ ![U 0 0, U 1 0]) 0 =
        ((hypotNorm (U 0 0) (U 1 0) : ℝ) : 𝕜) := by
      rw [conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coreBlock_apply_zero_zero,
      coreBlock_apply_one_zero, p] using hact
  have hR00_norm : ‖R 0 0‖ = 1 := by
    have hRR : (Rᴴ * R) 0 0 = 1 := by
      have : Rᴴ * R = 1 := by
        rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hR_unit
      rw [this, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hRR
    have hsum : ∑ i : Fin (m + 1), Rᴴ 0 i.succ * R i.succ 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hR_col i, mul_zero]
    rw [hsum, add_zero, Matrix.conjTranspose_apply] at hRR
    have h1 : ‖R 0 0‖ ^ 2 = 1 := by
      rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, RCLike.ofReal_one,
        ← RCLike.conj_mul, ← RCLike.star_def, hRR]
    nlinarith [norm_nonneg (R 0 0)]
  have hR00_one : R 0 0 = 1 := by
    rw [hR00_real] at hR00_norm ⊢
    rw [RCLike.norm_ofReal, abs_of_nonneg (hypotNorm_nonneg _ _)] at hR00_norm
    rw [hR00_norm, RCLike.ofReal_one]
  have hR_row : ∀ j : Fin (m + 1), R 0 j.succ = 0 := by
    intro j
    have h0 : (R * Rᴴ) 0 0 = 1 := by
      have : R * Rᴴ = 1 := by
        rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hR_unit
      rw [this, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0
    have hcast : (((‖R 0 0‖ ^ 2 + ∑ i : Fin (m + 1), ‖R 0 i.succ‖ ^ 2 : ℝ)) : 𝕜) = 1 := by
      have hterm : ∀ x : 𝕜, x * star x = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
        intro x; rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      have h0' : R 0 0 * star (R 0 0) + ∑ x : Fin (m + 1), R 0 x.succ * star (R 0 x.succ) = 1 := by
        simpa only [Matrix.conjTranspose_apply] using h0
      simp only [hterm] at h0'
      simpa only [RCLike.ofReal_add, RCLike.ofReal_sum] using h0'
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj, hR00_norm, one_pow] at hcast
    have hsum0 : ∑ i : Fin (m + 1), ‖R 0 i.succ‖ ^ 2 = 0 := by linarith
    have hj0 : ‖R 0 j.succ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  have hR_lift : R = liftTop (R.submatrix Fin.succ Fin.succ) := by
    ext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => rw [liftTop_zero_zero, hR00_one]
      | succ j' => rw [liftTop_zero_succ, hR_row j']
    | succ i' => cases j using Fin.cases with
      | zero => rw [liftTop_succ_zero, hR_col i']
      | succ j' => rfl
  refine ⟨hp, hR_lift, ?_, ?_⟩
  · rw [← liftTop_mem_unitaryGroup_iff, ← hR_lift]; exact hR_unit
  · rw [← isUpperHessenberg_liftTop_iff, ← hR_lift]; exact hR_hess

/-- Constructive factorization of every `(n + 1) × (n + 1)` unitary upper Hessenberg matrix `U`
into a `DescendingCores n 𝕜` chain and a single bottom-right unit-modulus phase. -/
noncomputable def DescendingCores.ofUnitaryHessenberg :
    ∀ {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜},
      U ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 → U.IsUpperHessenberg →
      UnitaryHessenbergFactorization n 𝕜
  | 0, U, hU, _ =>
      { cores := DescendingCores.one 0 𝕜
        phase := U 0 0
        phase_unitary := by
          have hUU : U * Uᴴ = 1 := by
            rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
          have h0 : (U * Uᴴ) 0 0 = 1 := by rw [hUU, Matrix.one_apply_eq]
          simpa [Matrix.mul_apply] using h0 }
  | m + 1, U, hU, hH =>
      let p := elimLeftBottom (U 0 0) (U 1 0)
      let R := (coreMatrix (0 : Fin (m + 1)) p.1 p.2)ᴴ * U
      let step := elimLeftBottom_step hU hH
      let sub := DescendingCores.ofUnitaryHessenberg step.2.2.1 step.2.2.2
      { cores := sub.cores.cons p.1 p.2 step.1
        phase := sub.phase
        phase_unitary := sub.phase_unitary }

/-- Exact reconstruction identity for `DescendingCores.ofUnitaryHessenberg`:
`U = cores.toMatrix * Matrix.diagonal (lastPhase n phase)`. -/
theorem DescendingCores.ofUnitaryHessenberg_eq :
    ∀ {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
      (hU : U ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (hH : U.IsUpperHessenberg),
      let res := DescendingCores.ofUnitaryHessenberg hU hH
      U = res.cores.toMatrix * Matrix.diagonal (lastPhase n res.phase)
  | 0, U, hU, _ => by
      dsimp only [DescendingCores.ofUnitaryHessenberg]
      rw [DescendingCores.one_toMatrix, Matrix.one_mul]
      ext i j; fin_cases i; fin_cases j; simp [lastPhase]
  | m + 1, U, hU, hH => by
      dsimp only [DescendingCores.ofUnitaryHessenberg]
      set p := elimLeftBottom (U 0 0) (U 1 0)
      set Q := coreMatrix (0 : Fin (m + 1)) p.1 p.2
      set R := Qᴴ * U
      have step := elimLeftBottom_step hU hH
      have ih := DescendingCores.ofUnitaryHessenberg_eq step.2.2.1 step.2.2.2
      set sub := DescendingCores.ofUnitaryHessenberg step.2.2.1 step.2.2.2
      have hR : R = liftTop (sub.cores.toMatrix * Matrix.diagonal (lastPhase m sub.phase)) := by
        calc R = liftTop (R.submatrix Fin.succ Fin.succ) := step.2.1
          _ = liftTop (sub.cores.toMatrix * Matrix.diagonal (lastPhase m sub.phase)) :=
            congrArg liftTop ih
      rw [liftTop_mul, liftTop_diagonal_lastPhase] at hR
      calc U = (Q * Qᴴ) * U := by
              rw [coreMatrix_mul_conjTranspose_self 0 step.1, Matrix.one_mul]
        _ = Q * R := Matrix.mul_assoc Q Qᴴ U
        _ = (Q * liftTop sub.cores.toMatrix) *
              Matrix.diagonal (lastPhase (m + 1) sub.phase) := by
            rw [hR, Matrix.mul_assoc]
        _ = (sub.cores.cons p.1 p.2 step.1).toMatrix *
              Matrix.diagonal (lastPhase (m + 1) sub.phase) := by
            rw [DescendingCores.toMatrix_succ]; rfl

/-- Constructive existence theorem matching `rqr.tex` equation `(2.1)`: every `(n + 1) × (n + 1)`
unitary upper Hessenberg matrix `U` factors into a `DescendingCores n 𝕜` chain times a single
unit-modulus phase at `(Fin.last n, Fin.last n)`. -/
theorem exists_descendingCores_of_unitary_isUpperHessenberg
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (hH : U.IsUpperHessenberg) :
    ∃ (D : DescendingCores n 𝕜) (d : 𝕜),
      d * star d = 1 ∧ U = D.toMatrix * Matrix.diagonal (lastPhase n d) :=
  let res := DescendingCores.ofUnitaryHessenberg hU hH
  ⟨res.cores, res.phase, res.phase_unitary, DescendingCores.ofUnitaryHessenberg_eq hU hH⟩

/-- When `U` is unitary, upper Hessenberg, and has determinant `1`, its bottom-right phase is `1`,
so `U` is represented *exactly* by a `DescendingCores n 𝕜` chain (`U = D.toMatrix`). -/
theorem exists_descendingCores_of_unitary_isUpperHessenberg_det_one
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (hH : U.IsUpperHessenberg)
    (hdet : U.det = 1) :
    ∃ D : DescendingCores n 𝕜, D.toMatrix = U := by
  let res := DescendingCores.ofUnitaryHessenberg hU hH
  have hEq := DescendingCores.ofUnitaryHessenberg_eq hU hH
  dsimp only at hEq
  have hd : res.phase = 1 := by
    have h := congrArg Matrix.det hEq
    rw [hdet, Matrix.det_mul, res.cores.det_toMatrix, one_mul, det_diagonal_lastPhase] at h
    exact h.symm
  refine ⟨res.cores, ?_⟩
  rw [hEq, hd, lastPhase_one, Matrix.diagonal_one, Matrix.mul_one]

end Factorization

/-! ### 4. Constructive `3 × 3` Turnovers (`turnoverRL`, `turnoverLR`) -/

section Turnovers

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Output parameters `(cOut, sOut, c1, s1, c2, s2)` of a `3 × 3` unitary core turnover. -/
structure TurnoverOutput (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Outer extracted cosine parameter (`Q` in `turnoverRL`, `Z` in `turnoverLR`). -/
  cOut : 𝕜
  /-- Outer extracted sine parameter. -/
  sOut : 𝕜
  /-- Unit-norm proof for `(cOut, sOut)`. -/
  out_unitary : cOut * star cOut + sOut * star sOut = 1
  /-- Upper-position cosine parameter in the rewritten pair. -/
  c1 : 𝕜
  /-- Upper-position sine parameter in the rewritten pair. -/
  s1 : 𝕜
  /-- Unit-norm proof for `(c1, s1)`. -/
  unitary1 : c1 * star c1 + s1 * star s1 = 1
  /-- Lower-position cosine parameter in the rewritten pair. -/
  c2 : 𝕜
  /-- Lower-position sine parameter in the rewritten pair. -/
  s2 : 𝕜
  /-- Unit-norm proof for `(c2, s2)`. -/
  unitary2 : c2 * star c2 + s2 * star s2 = 1

lemma elimLeftBottom_row2_eq_zero {M : Matrix (Fin 3) (Fin 3) 𝕜} :
    let pQ := elimLeftBottom (M 1 0) (M 2 0)
    ((coreMatrix (1 : Fin 2) pQ.1 pQ.2)ᴴ * M) 2 0 = 0 := by
  intro pQ
  have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [conjTranspose_coreMatrix]
  conv_lhs =>
    rw [h2]
    rw [(isCoreAt_coreMatrix (1 : Fin 2) (star pQ.1) (-pQ.2)).mul_apply_succ]
  rw [coreMatrix_apply_succ_castSucc, coreMatrix_apply_succ_succ, ← h1, ← h2]
  have hact : ((coreBlock pQ.1 pQ.2)ᴴ *ᵥ ![M 1 0, M 2 0]) 1 = 0 := by
    rw [conjTranspose_coreBlock_elimLeftBottom_mulVec]; rfl
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coreBlock_apply_zero_one,
    coreBlock_apply_one_one, pQ] using hact

lemma elimRightLeft_col0_eq_zero {M : Matrix (Fin 3) (Fin 3) 𝕜} :
    let pZ := elimRightLeft (M 2 0) (M 2 1)
    (M * coreMatrix (0 : Fin 2) pZ.1 pZ.2) 2 0 = 0 := by
  intro pZ
  have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  conv_lhs =>
    rw [h0]
    rw [(isCoreAt_coreMatrix (0 : Fin 2) pZ.1 pZ.2).apply_mul_castSucc]
  rw [coreMatrix_apply_castSucc_castSucc, coreMatrix_apply_succ_castSucc, ← h0, ← h1]
  have hact : (![M 2 0, M 2 1] ᵥ* coreBlock pZ.1 pZ.2) 0 = 0 := by
    rw [vecMul_coreBlock_elimRightLeft]; rfl
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, coreBlock_apply_zero_zero,
    coreBlock_apply_one_zero, pZ] using hact

lemma isUpperHessenberg_fin3_of_20 {M : Matrix (Fin 3) (Fin 3) 𝕜} (h20 : M 2 0 = 0) :
    M.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Right-to-left `3 × 3` unitary core turnover: given unitary parameters for
`A₀ * B₁ * Z₀`, constructs `(Q₁, A₀', B₁')` in `SU(2)` satisfying
`coreMatrix 0 cA sA * coreMatrix 1 cB sB * coreMatrix 0 cZ sZ =
 coreMatrix 1 out.cOut out.sOut * coreMatrix 0 out.c1 out.s1 * coreMatrix 1 out.c2 out.s2`. -/
noncomputable def turnoverRL {cA sA cB sB cZ sZ : 𝕜}
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1)
    (hZ : cZ * star cZ + sZ * star sZ = 1) : TurnoverOutput 𝕜 :=
  let M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    coreMatrix (0 : Fin 2) cA sA * coreMatrix (1 : Fin 2) cB sB * coreMatrix (0 : Fin 2) cZ sZ
  let pQ := elimLeftBottom (M 1 0) (M 2 0)
  let Q := coreMatrix (1 : Fin 2) pQ.1 pQ.2
  let M' := Qᴴ * M
  have hpQ_unit : pQ.1 * star pQ.1 + pQ.2 * star pQ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
  have hM'_unit : M' ∈ Matrix.unitaryGroup (Fin 3) 𝕜 :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup (coreMatrix_mem_unitaryGroup 1 hpQ_unit))
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (coreMatrix_mem_unitaryGroup 0 hA)
        (coreMatrix_mem_unitaryGroup 1 hB)) (coreMatrix_mem_unitaryGroup 0 hZ))
  have hM'_hess : M'.IsUpperHessenberg :=
    isUpperHessenberg_fin3_of_20 elimLeftBottom_row2_eq_zero
  let res := DescendingCores.ofUnitaryHessenberg hM'_unit hM'_hess
  { cOut := pQ.1
    sOut := pQ.2
    out_unitary := hpQ_unit
    c1 := res.cores.c 0
    s1 := res.cores.s 0
    unitary1 := res.cores.unitary 0
    c2 := res.cores.c 1
    s2 := res.cores.s 1
    unitary2 := res.cores.unitary 1 }

/-- Exact `3 × 3` matrix identity for `turnoverRL`:
`A₀ * B₁ * Z₀ = Q₁ * A₀' * B₁'`. -/
theorem turnoverRL_eq {cA sA cB sB cZ sZ : 𝕜}
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1)
    (hZ : cZ * star cZ + sZ * star sZ = 1) :
    let out := turnoverRL hA hB hZ
    coreMatrix (0 : Fin 2) cA sA * coreMatrix (1 : Fin 2) cB sB *
        coreMatrix (0 : Fin 2) cZ sZ =
      coreMatrix (1 : Fin 2) out.cOut out.sOut *
        coreMatrix (0 : Fin 2) out.c1 out.s1 *
        coreMatrix (1 : Fin 2) out.c2 out.s2 := by
  dsimp only [turnoverRL]
  set M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    coreMatrix (0 : Fin 2) cA sA * coreMatrix (1 : Fin 2) cB sB * coreMatrix (0 : Fin 2) cZ sZ
  set pQ := elimLeftBottom (M 1 0) (M 2 0)
  set Q := coreMatrix (1 : Fin 2) pQ.1 pQ.2
  set M' := Qᴴ * M
  have hpQ_unit : pQ.1 * star pQ.1 + pQ.2 * star pQ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimLeftBottom _ _)
  have hM'_unit : M' ∈ Matrix.unitaryGroup (Fin 3) 𝕜 :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup (coreMatrix_mem_unitaryGroup 1 hpQ_unit))
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (coreMatrix_mem_unitaryGroup 0 hA)
        (coreMatrix_mem_unitaryGroup 1 hB)) (coreMatrix_mem_unitaryGroup 0 hZ))
  have hM'_det : M'.det = 1 := by
    simp only [M', Q, M, Matrix.det_mul, Matrix.det_conjTranspose,
      det_coreMatrix_of_unitary _ hpQ_unit, det_coreMatrix_of_unitary _ hA,
      det_coreMatrix_of_unitary _ hB, det_coreMatrix_of_unitary _ hZ, star_one, mul_one]
  have hM'_hess : M'.IsUpperHessenberg :=
    isUpperHessenberg_fin3_of_20 elimLeftBottom_row2_eq_zero
  have hEq := DescendingCores.ofUnitaryHessenberg_eq hM'_unit hM'_hess
  set res := DescendingCores.ofUnitaryHessenberg hM'_unit hM'_hess
  have hd : res.phase = 1 := by
    have h := congrArg Matrix.det hEq
    rw [hM'_det, Matrix.det_mul, res.cores.det_toMatrix, one_mul, det_diagonal_lastPhase] at h
    exact h.symm
  have hM'_eq : M' = coreMatrix (0 : Fin 2) (res.cores.c 0) (res.cores.s 0) *
      coreMatrix (1 : Fin 2) (res.cores.c 1) (res.cores.s 1) := by
    rw [hEq, hd, lastPhase_one, Matrix.diagonal_one, Matrix.mul_one,
      DescendingCores.toMatrix_succ, DescendingCores.toMatrix_succ, DescendingCores.toMatrix_zero,
      liftTop_one, Matrix.mul_one, liftTop_coreMatrix]
    rfl
  calc M = (Q * Qᴴ) * M := by
          rw [coreMatrix_mul_conjTranspose_self 1 hpQ_unit, Matrix.one_mul]
    _ = Q * M' := Matrix.mul_assoc Q Qᴴ M
    _ = Q * (coreMatrix (0 : Fin 2) (res.cores.c 0) (res.cores.s 0) *
          coreMatrix (1 : Fin 2) (res.cores.c 1) (res.cores.s 1)) := by rw [hM'_eq]
    _ = Q * coreMatrix (0 : Fin 2) (res.cores.c 0) (res.cores.s 0) *
          coreMatrix (1 : Fin 2) (res.cores.c 1) (res.cores.s 1) := (Matrix.mul_assoc _ _ _).symm

/-- Left-to-right `3 × 3` unitary core turnover: given unitary parameters for
`Q₁ * A₀ * B₁`, constructs `(Z₀, A₀', B₁')` in `SU(2)` satisfying
`coreMatrix 1 cQ sQ * coreMatrix 0 cA sA * coreMatrix 1 cB sB =
 coreMatrix 0 out.c1 out.s1 * coreMatrix 1 out.c2 out.s2 * coreMatrix 0 out.cOut out.sOut`. -/
noncomputable def turnoverLR {cQ sQ cA sA cB sB : 𝕜}
    (hQ : cQ * star cQ + sQ * star sQ = 1)
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1) : TurnoverOutput 𝕜 :=
  let M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    coreMatrix (1 : Fin 2) cQ sQ * coreMatrix (0 : Fin 2) cA sA * coreMatrix (1 : Fin 2) cB sB
  let pZ := elimRightLeft (M 2 0) (M 2 1)
  let Z := coreMatrix (0 : Fin 2) pZ.1 pZ.2
  let M' := M * Z
  have hpZ_unit : pZ.1 * star pZ.1 + pZ.2 * star pZ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft _ _)
  have hM'_unit : M' ∈ Matrix.unitaryGroup (Fin 3) 𝕜 :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (coreMatrix_mem_unitaryGroup 1 hQ)
      (coreMatrix_mem_unitaryGroup 0 hA)) (coreMatrix_mem_unitaryGroup 1 hB))
      (coreMatrix_mem_unitaryGroup 0 hpZ_unit)
  have hM'_hess : M'.IsUpperHessenberg :=
    isUpperHessenberg_fin3_of_20 elimRightLeft_col0_eq_zero
  let res := DescendingCores.ofUnitaryHessenberg hM'_unit hM'_hess
  { cOut := star pZ.1
    sOut := -pZ.2
    out_unitary := by simpa [mul_comm] using hpZ_unit
    c1 := res.cores.c 0
    s1 := res.cores.s 0
    unitary1 := res.cores.unitary 0
    c2 := res.cores.c 1
    s2 := res.cores.s 1
    unitary2 := res.cores.unitary 1 }

/-- Exact `3 × 3` matrix identity for `turnoverLR`:
`Q₁ * A₀ * B₁ = A₀' * B₁' * Z₀`. -/
theorem turnoverLR_eq {cQ sQ cA sA cB sB : 𝕜}
    (hQ : cQ * star cQ + sQ * star sQ = 1)
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1) :
    let out := turnoverLR hQ hA hB
    coreMatrix (1 : Fin 2) cQ sQ * coreMatrix (0 : Fin 2) cA sA *
        coreMatrix (1 : Fin 2) cB sB =
      coreMatrix (0 : Fin 2) out.c1 out.s1 *
        coreMatrix (1 : Fin 2) out.c2 out.s2 *
        coreMatrix (0 : Fin 2) out.cOut out.sOut := by
  dsimp only [turnoverLR]
  set M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    coreMatrix (1 : Fin 2) cQ sQ * coreMatrix (0 : Fin 2) cA sA * coreMatrix (1 : Fin 2) cB sB
  set pZ := elimRightLeft (M 2 0) (M 2 1)
  set Z := coreMatrix (0 : Fin 2) pZ.1 pZ.2
  set M' := M * Z
  have hpZ_unit : pZ.1 * star pZ.1 + pZ.2 * star pZ.2 = 1 :=
    coreUnitary_iff_norm_sq.mpr (norm_sq_elimRightLeft _ _)
  have hM'_unit : M' ∈ Matrix.unitaryGroup (Fin 3) 𝕜 :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (coreMatrix_mem_unitaryGroup 1 hQ)
      (coreMatrix_mem_unitaryGroup 0 hA)) (coreMatrix_mem_unitaryGroup 1 hB))
      (coreMatrix_mem_unitaryGroup 0 hpZ_unit)
  have hM'_det : M'.det = 1 := by
    simp only [M', Z, M, Matrix.det_mul, det_coreMatrix_of_unitary _ hpZ_unit,
      det_coreMatrix_of_unitary _ hQ, det_coreMatrix_of_unitary _ hA,
      det_coreMatrix_of_unitary _ hB, mul_one]
  have hM'_hess : M'.IsUpperHessenberg :=
    isUpperHessenberg_fin3_of_20 elimRightLeft_col0_eq_zero
  have hEq := DescendingCores.ofUnitaryHessenberg_eq hM'_unit hM'_hess
  set res := DescendingCores.ofUnitaryHessenberg hM'_unit hM'_hess
  have hd : res.phase = 1 := by
    have h := congrArg Matrix.det hEq
    rw [hM'_det, Matrix.det_mul, res.cores.det_toMatrix, one_mul, det_diagonal_lastPhase] at h
    exact h.symm
  have hM'_eq : M' = coreMatrix (0 : Fin 2) (res.cores.c 0) (res.cores.s 0) *
      coreMatrix (1 : Fin 2) (res.cores.c 1) (res.cores.s 1) := by
    rw [hEq, hd, lastPhase_one, Matrix.diagonal_one, Matrix.mul_one,
      DescendingCores.toMatrix_succ, DescendingCores.toMatrix_succ, DescendingCores.toMatrix_zero,
      liftTop_one, Matrix.mul_one, liftTop_coreMatrix]
    rfl
  calc M = M * (Z * Zᴴ) := by
          rw [coreMatrix_mul_conjTranspose_self 0 hpZ_unit, Matrix.mul_one]
    _ = M' * Zᴴ := (Matrix.mul_assoc M Z Zᴴ).symm
    _ = coreMatrix (0 : Fin 2) (res.cores.c 0) (res.cores.s 0) *
          coreMatrix (1 : Fin 2) (res.cores.c 1) (res.cores.s 1) *
          coreMatrix (0 : Fin 2) (star pZ.1) (-pZ.2) := by
        rw [hM'_eq, conjTranspose_coreMatrix]

/-- Lifting `turnoverRL` into dimension `n + 2` at consecutive indices `(k.castSucc, k.succ)` for
`k : Fin n`: `A_k * B_{k+1} * Z_k = Q_{k+1} * A'_k * B'_{k+1}`. -/
theorem coreMatrix_turnoverRL_at {n : ℕ} (k : Fin n) {cA sA cB sB cZ sZ : 𝕜}
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1)
    (hZ : cZ * star cZ + sZ * star sZ = 1) :
    let out := turnoverRL hA hB hZ
    coreMatrix k.castSucc cA sA * coreMatrix k.succ cB sB * coreMatrix k.castSucc cZ sZ =
      coreMatrix k.succ out.cOut out.sOut * coreMatrix k.castSucc out.c1 out.s1 *
        coreMatrix k.succ out.c2 out.s2 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      cases m with
      | zero => exact turnoverRL_eq hA hB hZ
      | succ m' =>
        have ih0 := ih (0 : Fin (m' + 1))
        dsimp only at ih0 ⊢
        have hL := congrArg (liftBot (m := m' + 3)) ih0
        simp only [liftBot_mul, liftBot_coreMatrix] at hL
        exact hL
    | succ k' =>
      have ih' := ih k'
      dsimp only at ih' ⊢
      have hL := congrArg (liftTop (m := m + 2)) ih'
      simp only [liftTop_mul, liftTop_coreMatrix] at hL
      exact hL

/-- Lifting `turnoverLR` into dimension `n + 2` at consecutive indices `(k.castSucc, k.succ)` for
`k : Fin n`: `Q_{k+1} * A_k * B_{k+1} = A'_k * B'_{k+1} * Z_k`. -/
theorem coreMatrix_turnoverLR_at {n : ℕ} (k : Fin n) {cQ sQ cA sA cB sB : 𝕜}
    (hQ : cQ * star cQ + sQ * star sQ = 1)
    (hA : cA * star cA + sA * star sA = 1)
    (hB : cB * star cB + sB * star sB = 1) :
    let out := turnoverLR hQ hA hB
    coreMatrix k.succ cQ sQ * coreMatrix k.castSucc cA sA * coreMatrix k.succ cB sB =
      coreMatrix k.castSucc out.c1 out.s1 * coreMatrix k.succ out.c2 out.s2 *
        coreMatrix k.castSucc out.cOut out.sOut := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      cases m with
      | zero => exact turnoverLR_eq hQ hA hB
      | succ m' =>
        have ih0 := ih (0 : Fin (m' + 1))
        dsimp only at ih0 ⊢
        have hL := congrArg (liftBot (m := m' + 3)) ih0
        simp only [liftBot_mul, liftBot_coreMatrix] at hL
        exact hL
    | succ k' =>
      have ih' := ih k'
      dsimp only at ih' ⊢
      have hL := congrArg (liftTop (m := m + 2)) ih'
      simp only [liftTop_mul, liftTop_coreMatrix] at hL
      exact hL

end Turnovers

/-! ### 5. Chain-Level Turnovers and Boundary Fusions on `DescendingCores` -/

section ChainOperations

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Update a single factor `(cₖ, sₖ)` of a `DescendingCores n 𝕜` chain at index `k`. -/
def DescendingCores.setAt (U : DescendingCores n 𝕜) (k : Fin n) (c' s' : 𝕜)
    (h' : c' * star c' + s' * star s' = 1) : DescendingCores n 𝕜 where
  c j := if j = k then c' else U.c j
  s j := if j = k then s' else U.s j
  unitary j := by by_cases hj : j = k <;> simp [hj, h', U.unitary j]

@[simp, grind =]
theorem DescendingCores.setAt_c_self (U : DescendingCores n 𝕜) (k : Fin n) (c' s' : 𝕜)
    (h' : c' * star c' + s' * star s' = 1) : (U.setAt k c' s' h').c k = c' := by
  simp [DescendingCores.setAt]

@[simp, grind =]
theorem DescendingCores.setAt_s_self (U : DescendingCores n 𝕜) (k : Fin n) (c' s' : 𝕜)
    (h' : c' * star c' + s' * star s' = 1) : (U.setAt k c' s' h').s k = s' := by
  simp [DescendingCores.setAt]

@[simp, grind =]
theorem DescendingCores.setAt_c_of_ne (U : DescendingCores n 𝕜) {j k : Fin n} (hjk : j ≠ k)
    (c' s' : 𝕜) (h' : c' * star c' + s' * star s' = 1) :
    (U.setAt k c' s' h').c j = U.c j := by
  simp [DescendingCores.setAt, hjk]

@[simp, grind =]
theorem DescendingCores.setAt_s_of_ne (U : DescendingCores n 𝕜) {j k : Fin n} (hjk : j ≠ k)
    (c' s' : 𝕜) (h' : c' * star c' + s' * star s' = 1) :
    (U.setAt k c' s' h').s j = U.s j := by
  simp [DescendingCores.setAt, hjk]

private lemma comm_prodFrom_of_lt {m : ℕ} (U : DescendingCores m 𝕜) {l : Fin m}
    {G : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hG : IsCoreAt l G) :
    ∀ {k : ℕ}, (l : ℕ) + 1 < k → G * U.prodFrom k = U.prodFrom k * G
  | k, hlk => by
    by_cases hk : k < m
    · rw [U.prodFrom_lt hk, ← Matrix.mul_assoc]
      have hcomm : G * U.factor ⟨k, hk⟩ = U.factor ⟨k, hk⟩ * G :=
        hG.mul_comm (Or.inl hlk) (isCoreAt_coreMatrix ⟨k, hk⟩ _ _)
      rw [hcomm, Matrix.mul_assoc, comm_prodFrom_of_lt U hG (by omega), ← Matrix.mul_assoc]
    · rw [U.prodFrom_eq_one_of_le (Nat.not_lt.mp hk), Matrix.mul_one, Matrix.one_mul]
termination_by k => m - k

private lemma comm_prodTo_of_lt {m : ℕ} (U : DescendingCores m 𝕜) {l : Fin m}
    {G : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hG : IsCoreAt l G) :
    ∀ {k : ℕ}, k < (l : ℕ) → U.prodTo k * G = G * U.prodTo k
  | 0, _ => by rw [U.prodTo_zero, Matrix.one_mul, Matrix.mul_one]
  | k + 1, hkl => by
    have hk : k < m := Nat.lt_trans (Nat.lt_succ_of_le (le_refl k)) (Nat.lt_trans hkl l.isLt)
    rw [U.prodTo_succ_lt hk, Matrix.mul_assoc]
    have hcomm : U.factor ⟨k, hk⟩ * G = G * U.factor ⟨k, hk⟩ :=
      (isCoreAt_coreMatrix ⟨k, hk⟩ _ _).mul_comm (Or.inl (by simp; omega)) hG
    rw [hcomm, ← Matrix.mul_assoc, comm_prodTo_of_lt U hG (Nat.lt_of_succ_lt hkl),
      Matrix.mul_assoc]

private lemma prodTo_setAt_of_le {m : ℕ} (U : DescendingCores m 𝕜) {p : Fin m} (c' s' : 𝕜)
    (h' : c' * star c' + s' * star s' = 1) :
    ∀ {k : ℕ}, k ≤ (p : ℕ) → (U.setAt p c' s' h').prodTo k = U.prodTo k
  | 0, _ => rfl
  | k + 1, hkp => by
    have hk : k < m := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkp) p.isLt
    have hne : ⟨k, hk⟩ ≠ p := by intro h; have := congrArg Fin.val h; simp at this; omega
    rw [(U.setAt p c' s' h').prodTo_succ_lt hk, U.prodTo_succ_lt hk,
      prodTo_setAt_of_le U c' s' h' (Nat.le_of_succ_le hkp)]
    simp [DescendingCores.factor, DescendingCores.setAt_c_of_ne _ hne,
      DescendingCores.setAt_s_of_ne _ hne]

private lemma prodFrom_setAt_of_gt {m : ℕ} (U : DescendingCores m 𝕜) {p : Fin m} (c' s' : 𝕜)
    (h' : c' * star c' + s' * star s' = 1) :
    ∀ {k : ℕ}, (p : ℕ) < k → (U.setAt p c' s' h').prodFrom k = U.prodFrom k
  | k, hpk => by
    by_cases hk : k < m
    · have hne : ⟨k, hk⟩ ≠ p := by intro h; have := congrArg Fin.val h; simp at this; omega
      rw [(U.setAt p c' s' h').prodFrom_lt hk, U.prodFrom_lt hk,
        prodFrom_setAt_of_gt U c' s' h' (Nat.lt_succ_of_lt hpk)]
      simp [DescendingCores.factor, DescendingCores.setAt_c_of_ne _ hne,
        DescendingCores.setAt_s_of_ne _ hne]
    · rw [(U.setAt p c' s' h').prodFrom_eq_one_of_le (Nat.not_lt.mp hk),
        U.prodFrom_eq_one_of_le (Nat.not_lt.mp hk)]
termination_by k => m - k

/-- Top boundary fusion (`fuseTop`): given a left core `coreMatrix 0 cQ sQ` multiplying
`U : DescendingCores (n + 1) 𝕜` on the left, returns `U'` with fused factor `0` and identical
tail, satisfying `coreMatrix 0 cQ sQ * U.toMatrix = U'.toMatrix`. -/
def DescendingCores.fuseTop (U : DescendingCores (n + 1) 𝕜) (cQ sQ : 𝕜)
    (hQ : cQ * star cQ + sQ * star sQ = 1) : DescendingCores (n + 1) 𝕜 :=
  U.setAt 0 (cQ * U.c 0 - star sQ * U.s 0) (sQ * U.c 0 + star cQ * U.s 0)
    (core_unitary_mul hQ (U.unitary 0))

theorem DescendingCores.fuseTop_tail (U : DescendingCores (n + 1) 𝕜) (cQ sQ : 𝕜)
    (hQ : cQ * star cQ + sQ * star sQ = 1) : (U.fuseTop cQ sQ hQ).tail = U.tail := by
  ext k <;> simp [DescendingCores.fuseTop, DescendingCores.tail, Fin.succ_ne_zero]

theorem DescendingCores.fuseTop_toMatrix (U : DescendingCores (n + 1) 𝕜) (cQ sQ : 𝕜)
    (hQ : cQ * star cQ + sQ * star sQ = 1) :
    (U.fuseTop cQ sQ hQ).toMatrix = coreMatrix 0 cQ sQ * U.toMatrix := by
  rw [DescendingCores.toMatrix_succ, DescendingCores.toMatrix_succ, U.fuseTop_tail,
    ← Matrix.mul_assoc]
  congr 1
  simp [DescendingCores.fuseTop, coreMatrix_mul_coreMatrix]

/-- Bottom boundary fusion (`fuseBottom`): given a right core `coreMatrix (Fin.last n) cZ sZ`
multiplying `U : DescendingCores (n + 1) 𝕜` on the right, returns `U'` with fused factor
`Fin.last n` and identical prefix `init`, satisfying
`U.toMatrix * coreMatrix (Fin.last n) cZ sZ = U'.toMatrix`. -/
def DescendingCores.fuseBottom (U : DescendingCores (n + 1) 𝕜) (cZ sZ : 𝕜)
    (hZ : cZ * star cZ + sZ * star sZ = 1) : DescendingCores (n + 1) 𝕜 :=
  U.setAt (Fin.last n) (U.c (Fin.last n) * cZ - star (U.s (Fin.last n)) * sZ)
    (U.s (Fin.last n) * cZ + star (U.c (Fin.last n)) * sZ) (core_unitary_mul (U.unitary _) hZ)

theorem DescendingCores.fuseBottom_init (U : DescendingCores (n + 1) 𝕜) (cZ sZ : 𝕜)
    (hZ : cZ * star cZ + sZ * star sZ = 1) : (U.fuseBottom cZ sZ hZ).init = U.init := by
  ext k <;> simp [DescendingCores.fuseBottom, DescendingCores.init]

theorem DescendingCores.fuseBottom_toMatrix (U : DescendingCores (n + 1) 𝕜) (cZ sZ : 𝕜)
    (hZ : cZ * star cZ + sZ * star sZ = 1) :
    (U.fuseBottom cZ sZ hZ).toMatrix = U.toMatrix * coreMatrix (Fin.last n) cZ sZ := by
  rw [DescendingCores.toMatrix_eq_liftBot_mul, DescendingCores.toMatrix_eq_liftBot_mul,
    U.fuseBottom_init, Matrix.mul_assoc]
  congr 1
  simp [DescendingCores.fuseBottom, coreMatrix_mul_coreMatrix]

end ChainOperations

section ChainTurnovers

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Chain-level right-to-left turnover (`applyRightCore`): moves a right core
`coreMatrix k.castSucc cZ sZ` (`k : Fin n`) left across `U : DescendingCores (n + 1) 𝕜`,
producing left core parameters `(cQ, sQ)` at `k.succ` and an updated chain `U'` differing from `U`
only at `{k.castSucc, k.succ}`, satisfying
`U.toMatrix * coreMatrix k.castSucc cZ sZ = coreMatrix k.succ cQ sQ * U'.toMatrix`. -/
noncomputable def DescendingCores.applyRightCore (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (cZ sZ : 𝕜) (hZ : cZ * star cZ + sZ * star sZ = 1) :
    𝕜 × 𝕜 × DescendingCores (n + 1) 𝕜 :=
  let out := turnoverRL (U.unitary k.castSucc) (U.unitary k.succ) hZ
  let U1 := U.setAt k.castSucc out.c1 out.s1 out.unitary1
  let U2 := U1.setAt k.succ out.c2 out.s2 out.unitary2
  (out.cOut, out.sOut, U2)

theorem DescendingCores.applyRightCore_out_unitary (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cZ sZ : 𝕜} (hZ : cZ * star cZ + sZ * star sZ = 1) :
    let res := U.applyRightCore k cZ sZ hZ
    res.1 * star res.1 + res.2.1 * star res.2.1 = 1 :=
  (turnoverRL (U.unitary k.castSucc) (U.unitary k.succ) hZ).out_unitary

theorem DescendingCores.applyRightCore_c_of_ne (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cZ sZ : 𝕜} (hZ : cZ * star cZ + sZ * star sZ = 1) {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) :
    (U.applyRightCore k cZ sZ hZ).2.2.c j = U.c j := by
  simp [DescendingCores.applyRightCore, hj1, hj2]

theorem DescendingCores.applyRightCore_s_of_ne (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cZ sZ : 𝕜} (hZ : cZ * star cZ + sZ * star sZ = 1) {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) :
    (U.applyRightCore k cZ sZ hZ).2.2.s j = U.s j := by
  simp [DescendingCores.applyRightCore, hj1, hj2]

theorem DescendingCores.applyRightCore_eq (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cZ sZ : 𝕜} (hZ : cZ * star cZ + sZ * star sZ = 1) :
    let res := U.applyRightCore k cZ sZ hZ
    U.toMatrix * coreMatrix k.castSucc cZ sZ =
      coreMatrix k.succ res.1 res.2.1 * res.2.2.toMatrix := by
  dsimp only [DescendingCores.applyRightCore]
  set out := turnoverRL (U.unitary k.castSucc) (U.unitary k.succ) hZ
  set U1 := U.setAt k.castSucc out.c1 out.s1 out.unitary1
  set U2 := U1.setAt k.succ out.c2 out.s2 out.unitary2
  have hSplit : U.toMatrix =
      U.prodTo k * (U.factor k.castSucc * U.factor k.succ) * U.prodFrom (k + 2) := by
    rw [← U.prodTo_mul_prodFrom k, U.prodFrom_lt (Nat.lt_succ_of_lt k.isLt),
      U.prodFrom_lt (Nat.succ_lt_succ k.isLt)]
    have hfk0 : (⟨(k : ℕ), Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k.castSucc := rfl
    have hfk1 : (⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n + 1)) = k.succ := rfl
    rw [hfk0, hfk1]; simp only [Matrix.mul_assoc]
  have hU2_prodTo : U2.prodTo k = U.prodTo k := by
    rw [prodTo_setAt_of_le _ _ _ _ (by simp), prodTo_setAt_of_le _ _ _ _ (by simp)]
  have hU2_prodFrom : U2.prodFrom (k + 2) = U.prodFrom (k + 2) := by
    rw [prodFrom_setAt_of_gt _ _ _ _ (by simp), prodFrom_setAt_of_gt _ _ _ _ (by simp)]
  have hU2_f1 : U2.factor k.castSucc = coreMatrix k.castSucc out.c1 out.s1 := by
    simp [U2, U1, DescendingCores.factor, Fin.castSucc_lt_succ.ne]
  have hU2_f2 : U2.factor k.succ = coreMatrix k.succ out.c2 out.s2 := by
    simp [U2, DescendingCores.factor]
  have hU2_split : U2.toMatrix =
      U.prodTo k * (coreMatrix k.castSucc out.c1 out.s1 * coreMatrix k.succ out.c2 out.s2) *
        U.prodFrom (k + 2) := by
    rw [← U2.prodTo_mul_prodFrom k, U2.prodFrom_lt (Nat.lt_succ_of_lt k.isLt),
      U2.prodFrom_lt (Nat.succ_lt_succ k.isLt), hU2_prodTo, hU2_prodFrom]
    have hfk0 : (⟨(k : ℕ), Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k.castSucc := rfl
    have hfk1 : (⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n + 1)) = k.succ := rfl
    rw [hfk0, hfk1, hU2_f1, hU2_f2]; simp only [Matrix.mul_assoc]
  have hZ_comm := comm_prodFrom_of_lt U (isCoreAt_coreMatrix k.castSucc cZ sZ) (k := (k : ℕ) + 2)
    (by simp)
  have hQ_comm := comm_prodTo_of_lt U (isCoreAt_coreMatrix k.succ out.cOut out.sOut)
    (k := (k : ℕ)) (by simp)
  have hTurn := coreMatrix_turnoverRL_at k (U.unitary k.castSucc) (U.unitary k.succ) hZ
  dsimp only at hTurn
  dsimp only [DescendingCores.factor] at hSplit
  calc U.toMatrix * coreMatrix k.castSucc cZ sZ
      = U.prodTo k * (coreMatrix k.castSucc (U.c k.castSucc) (U.s k.castSucc) *
          coreMatrix k.succ (U.c k.succ) (U.s k.succ)) *
          (U.prodFrom (k + 2) * coreMatrix k.castSucc cZ sZ) := by
          rw [hSplit, Matrix.mul_assoc]
    _ = U.prodTo k * ((coreMatrix k.castSucc (U.c k.castSucc) (U.s k.castSucc) *
          coreMatrix k.succ (U.c k.succ) (U.s k.succ)) *
          coreMatrix k.castSucc cZ sZ) * U.prodFrom (k + 2) := by
          rw [← hZ_comm]; simp only [Matrix.mul_assoc]
    _ = (U.prodTo k * coreMatrix k.succ out.cOut out.sOut) *
          (coreMatrix k.castSucc out.c1 out.s1 * coreMatrix k.succ out.c2 out.s2) *
          U.prodFrom (k + 2) := by
          rw [hTurn]; simp only [out, Matrix.mul_assoc]
    _ = coreMatrix k.succ out.cOut out.sOut * U2.toMatrix := by
          rw [hQ_comm, hU2_split]; simp only [Matrix.mul_assoc]

/-- Chain-level left-to-right turnover (`applyLeftCore`): moves a left core
`coreMatrix k.succ cQ sQ` (`k : Fin n`) right across `U : DescendingCores (n + 1) 𝕜`,
producing right core parameters `(cZ, sZ)` at `k.castSucc` and an updated chain `U'` differing from
`U` only at `{k.castSucc, k.succ}`, satisfying
`coreMatrix k.succ cQ sQ * U.toMatrix = U'.toMatrix * coreMatrix k.castSucc cZ sZ`. -/
noncomputable def DescendingCores.applyLeftCore (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    (cQ sQ : 𝕜) (hQ : cQ * star cQ + sQ * star sQ = 1) :
    𝕜 × 𝕜 × DescendingCores (n + 1) 𝕜 :=
  let out := turnoverLR hQ (U.unitary k.castSucc) (U.unitary k.succ)
  let U1 := U.setAt k.castSucc out.c1 out.s1 out.unitary1
  let U2 := U1.setAt k.succ out.c2 out.s2 out.unitary2
  (out.cOut, out.sOut, U2)

theorem DescendingCores.applyLeftCore_out_unitary (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cQ sQ : 𝕜} (hQ : cQ * star cQ + sQ * star sQ = 1) :
    let res := U.applyLeftCore k cQ sQ hQ
    res.1 * star res.1 + res.2.1 * star res.2.1 = 1 :=
  (turnoverLR hQ (U.unitary k.castSucc) (U.unitary k.succ)).out_unitary

theorem DescendingCores.applyLeftCore_c_of_ne (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cQ sQ : 𝕜} (hQ : cQ * star cQ + sQ * star sQ = 1) {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) :
    (U.applyLeftCore k cQ sQ hQ).2.2.c j = U.c j := by
  simp [DescendingCores.applyLeftCore, hj1, hj2]

theorem DescendingCores.applyLeftCore_s_of_ne (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cQ sQ : 𝕜} (hQ : cQ * star cQ + sQ * star sQ = 1) {j : Fin (n + 1)}
    (hj1 : j ≠ k.castSucc) (hj2 : j ≠ k.succ) :
    (U.applyLeftCore k cQ sQ hQ).2.2.s j = U.s j := by
  simp [DescendingCores.applyLeftCore, hj1, hj2]

theorem DescendingCores.applyLeftCore_eq (U : DescendingCores (n + 1) 𝕜) (k : Fin n)
    {cQ sQ : 𝕜} (hQ : cQ * star cQ + sQ * star sQ = 1) :
    let res := U.applyLeftCore k cQ sQ hQ
    coreMatrix k.succ cQ sQ * U.toMatrix =
      res.2.2.toMatrix * coreMatrix k.castSucc res.1 res.2.1 := by
  dsimp only [DescendingCores.applyLeftCore]
  set out := turnoverLR hQ (U.unitary k.castSucc) (U.unitary k.succ)
  set U1 := U.setAt k.castSucc out.c1 out.s1 out.unitary1
  set U2 := U1.setAt k.succ out.c2 out.s2 out.unitary2
  have hSplit : U.toMatrix =
      U.prodTo k * (U.factor k.castSucc * U.factor k.succ) * U.prodFrom (k + 2) := by
    rw [← U.prodTo_mul_prodFrom k, U.prodFrom_lt (Nat.lt_succ_of_lt k.isLt),
      U.prodFrom_lt (Nat.succ_lt_succ k.isLt)]
    have hfk0 : (⟨(k : ℕ), Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k.castSucc := rfl
    have hfk1 : (⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n + 1)) = k.succ := rfl
    rw [hfk0, hfk1]; simp only [Matrix.mul_assoc]
  have hU2_prodTo : U2.prodTo k = U.prodTo k := by
    rw [prodTo_setAt_of_le _ _ _ _ (by simp), prodTo_setAt_of_le _ _ _ _ (by simp)]
  have hU2_prodFrom : U2.prodFrom (k + 2) = U.prodFrom (k + 2) := by
    rw [prodFrom_setAt_of_gt _ _ _ _ (by simp), prodFrom_setAt_of_gt _ _ _ _ (by simp)]
  have hU2_f1 : U2.factor k.castSucc = coreMatrix k.castSucc out.c1 out.s1 := by
    simp [U2, U1, DescendingCores.factor, Fin.castSucc_lt_succ.ne]
  have hU2_f2 : U2.factor k.succ = coreMatrix k.succ out.c2 out.s2 := by
    simp [U2, DescendingCores.factor]
  have hU2_split : U2.toMatrix =
      U.prodTo k * (coreMatrix k.castSucc out.c1 out.s1 * coreMatrix k.succ out.c2 out.s2) *
        U.prodFrom (k + 2) := by
    rw [← U2.prodTo_mul_prodFrom k, U2.prodFrom_lt (Nat.lt_succ_of_lt k.isLt),
      U2.prodFrom_lt (Nat.succ_lt_succ k.isLt), hU2_prodTo, hU2_prodFrom]
    have hfk0 : (⟨(k : ℕ), Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k.castSucc := rfl
    have hfk1 : (⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n + 1)) = k.succ := rfl
    rw [hfk0, hfk1, hU2_f1, hU2_f2]; simp only [Matrix.mul_assoc]
  have hQ_comm := comm_prodTo_of_lt U (isCoreAt_coreMatrix k.succ cQ sQ) (k := (k : ℕ)) (by simp)
  have hZ_comm := comm_prodFrom_of_lt U (isCoreAt_coreMatrix k.castSucc out.cOut out.sOut)
    (k := (k : ℕ) + 2) (by simp)
  have hTurn := coreMatrix_turnoverLR_at k hQ (U.unitary k.castSucc) (U.unitary k.succ)
  dsimp only at hTurn
  dsimp only [DescendingCores.factor] at hSplit
  calc coreMatrix k.succ cQ sQ * U.toMatrix
      = (coreMatrix k.succ cQ sQ * U.prodTo k) *
          (coreMatrix k.castSucc (U.c k.castSucc) (U.s k.castSucc) *
          coreMatrix k.succ (U.c k.succ) (U.s k.succ)) * U.prodFrom (k + 2) := by
          rw [hSplit]; simp only [Matrix.mul_assoc]
    _ = U.prodTo k * (coreMatrix k.succ cQ sQ *
          coreMatrix k.castSucc (U.c k.castSucc) (U.s k.castSucc) *
          coreMatrix k.succ (U.c k.succ) (U.s k.succ)) * U.prodFrom (k + 2) := by
          rw [← hQ_comm]; simp only [Matrix.mul_assoc]
    _ = U.prodTo k * (coreMatrix k.castSucc out.c1 out.s1 * coreMatrix k.succ out.c2 out.s2) *
          (coreMatrix k.castSucc out.cOut out.sOut * U.prodFrom (k + 2)) := by
          rw [hTurn]; simp only [out, Matrix.mul_assoc]
    _ = U2.toMatrix * coreMatrix k.castSucc out.cOut out.sOut := by
          rw [hZ_comm, hU2_split]; simp only [Matrix.mul_assoc]

end ChainTurnovers

end Papers.arxiv_2411_17671

